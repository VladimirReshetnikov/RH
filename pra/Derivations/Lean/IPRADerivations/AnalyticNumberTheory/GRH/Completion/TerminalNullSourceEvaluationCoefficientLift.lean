import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationCoefficientRetained

/-! For integral left minors replace each spaced coefficient by the corresponding lifted vector entry. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalHorner (qmul subst_qmul evaluate subst_evaluate)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open MinorLift (gate subst_gate subst_spaced kernel subst_kernel)
open MinorSite (localLeft subst_localLeft subst_polynomial subst_degree)
open Primes (prime)
open Fermat (subst_prime)
open SpreadCodedPAdicIntegrality (qIntegral subst_qIntegral)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def liftedTerm (q F W j X D s i : PTm n) :=
  qmul (localLeft X D s i)
    (visibleNat (entry (polynomialVector q F W (MinorSite.polynomial D s i) (MinorSite.degree D s i)) j))
ipra_subst liftedTerm [MinorSite.subst_polynomial,MinorSite.subst_degree]

def liftedBody : PTm 2 :=
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := sndT (sndT (var 1))
  liftedTerm (fstT a) (sndT a) (fstT b) (sndT b) (fstT c) (fstT (sndT c)) (sndT (sndT c)) (var 0)

theorem lifted_body_at (q F W j X D s i : PTm n) :
    Γ ⊢[PRAAx] inst2 liftedBody i (pairT (pairT q F) (retainedData W j X D s)) ≐
      qmul (localLeft X D s i)
        (visibleNat (entry (polynomialVector q F W (MinorSite.polynomial D s i) (MinorSite.degree D s i)) j)) := by
  change Γ ⊢[PRAAx] _ ≐ liftedTerm q F W j X D s i
  simp only [inst2,liftedBody,subst_liftedTerm,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have a := fst_pair (Γ := Γ) (pairT q F) (retainedData W j X D s)
  have t := snd_pair (Γ := Γ) (pairT q F) (retainedData W j X D s)
  unfold retainedData at a t ⊢
  ipra_congr (liftedTerm (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [a.fstE,a.sndE,t.fstE.fstE,t.fstE.sndE,t.sndE.fstE,t.sndE.sndE.fstE,
      t.sndE.sndE.sndE,.eqRefl i] using [subst_liftedTerm]

def liftedCoefficient (q F W j X D s : PTm n) :=
  GaussianRationalFiniteSum.sum liftedBody (retainedSize D s) (pairT (pairT q F) (retainedData W j X D s))
ipra_subst liftedCoefficient [GaussianRationalFiniteSum.subst_sum]

def leftIntegral (p X D s : PTm n) :=
  Fm.all (lt (var 0) (retainedSize (Syn.shift D) (Syn.shift s)) ⟶
    qIntegral (Syn.shift p) (localLeft (Syn.shift X) (Syn.shift D) (Syn.shift s) (var 0)))
ipra_subst leftIntegral [Syn.subst_shift,Syn.shift_subst]

theorem lifted_term_agrees (p k F W j X D s i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] lt j F)
    (hi : Γ ⊢[PRAAx] qIntegral p (localLeft X D s i)) :
    Γ ⊢[PRAAx] qAgrees p k
      (inst2 liftedBody i (pairT (pairT (pw p k) F) (retainedData W j X D s)))
      (inst2 retainedBody i (retainedData W j X D s)) := by
  refine q_agree_congr (lifted_body_at _ _ _ _ _ _ _ _).eqSymm (retained_body_at _ _ _ _ _ _).eqSymm ?_
  exact q_agree_mul hp hi (visible_integral _ _ hp) (q_agree_self _ _ hp)
    (MinorLift.cell_residue p k F W j (retainedFilling (tupleFamily D s) i)
      (MinorSite.radix D s) (MinorSite.count D s) hp hj)

theorem lifted_coefficient_agrees (p k F W j X D s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] lt j F)
    (hi : Γ ⊢[PRAAx] leftIntegral p X D s) :
    Γ ⊢[PRAAx] qAgrees p k (liftedCoefficient (pw p k) F W j X D s)
      (retainedCoefficient W j X D s) := by
  refine q_agree_sum liftedBody retainedBody _ _ _ _ _ hp ?_
  ipra_enter [ha] with [hp,hj] using [subst_retainedData,subst_retainedSize,subst_pairT,subst_prime]
  exact lifted_term_agrees _ _ _ _ _ _ _ _ _ hp hj (hi.allOpen.wk.impE ha)

theorem lifted_interpolation (p k F W j Q X D s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W)
    (hj : Γ ⊢[PRAAx] lt j F) (hs : Γ ⊢[PRAAx] lt s Q)
    (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) (hi : Γ ⊢[PRAAx] leftIntegral p X D s) :
    Γ ⊢[PRAAx] qAgrees p k (liftedCoefficient (pw p k) F W j X D s)
      (interpolation W j (MinorLift.bound D (retainedBase D Q) F Q) X D s) :=
  q_agree_congr (.eqRefl _) (interpolation_eq_retained W j F Q X D s hW hj hs ok).eqSymm
    (lifted_coefficient_agrees p k F W j X D s hp hj hi)

#print axioms lifted_interpolation
#print axioms lifted_body_at
#print axioms lifted_term_agrees
#print axioms lifted_coefficient_agrees

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
