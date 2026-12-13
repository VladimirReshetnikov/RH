import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayUnitRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadEvaluate

/-! Bound the degree of a replayed dot product, then encode the Gaussian
evaluation sum using the same row and address data as the component calculation. -/

set_option autoImplicit false
set_option maxHeartbeats 970000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueUnitSearch (coordinateVector subst_coordinateVector coordinate_vector_at)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at scalar_vector_coordinates)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (address subst_address address_lt volume subst_volume)
open Primes (prime)
open Fermat (subst_prime)
open ReplayLinear (unitDirections unitValues labelsBounded unitData subst_unitData unitBody unitSum unit_body_at)
open MinorSubst (powerSites subst_powerSites)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem degree_dot (E : PTm 2) (p F S H Q b m d z Y s i k x B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] lt s Q) (hi : Γ ⊢[PRAAx] lt i b)
    (rows : Γ ⊢[PRAAx] unitDirections E F m Y k x) (bound : Γ ⊢[PRAAx] labelsBounded E m x B) :
    Γ ⊢[PRAAx] low F (ReplaySource.dot p F S H Y (unitValues p F H Q b m d z) b m s i k) B := by
  refine degree _ _ _ ?_
  ipra_enter [hl,high] with [hp,hs,hi,rows,bound] using [subst_prime,ReplaySource.subst_dot,
    ReplayLinear.subst_unitValues,ReplayLinear.subst_unitDirections,ReplayLinear.subst_labelsBounded]
  exact ReplayLinear.unit_dot_above E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hs hi hl rows bound high

def powerBody (E : PTm 2) : PTm 2 :=
  let r := fstT (var 1)
  let t := sndT (var 1)
  qmul (visibleNat (pw (sndT r) (inst2 E (var 0) (fstT r)))) (cell (fstT t) (sndT t) (var 0))

def powerSum (E : PTm 2) (m x t A i : PTm n) :=
  GaussianRationalFiniteSum.sum (powerBody E) m (unitData x t A i)
ipra_subst powerSum [GaussianRationalFiniteSum.subst_sum]

theorem power_body_at (E : PTm 2) (x t A i a : PTm n) :
    Γ ⊢[PRAAx] inst2 (powerBody E) a (unitData x t A i) ≐
      qmul (visibleNat (pw t (inst2 E a x))) (cell A i a) := by
  rw [inst2]
  simp only [powerBody,unitData,subst_qmul,subst_visibleNat,pw,subst_ap2,subst_inst2,subst_cell,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have r := fst_pair (Γ := Γ) (pairT x t) (pairT A i)
  have u := snd_pair (Γ := Γ) (pairT x t) (pairT A i)
  exact qmul_congr (visible_congr (congrAp2 powF (congrInst2 E (.eqRefl _) r.fstE) r.sndE))
    (entry_congr (entry_congr u.fstE u.sndE) (.eqRefl _))

#print axioms degree_dot
#print axioms power_body_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
