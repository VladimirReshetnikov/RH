import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitNormalizedLevel

/-! Use one scalar table throughout the character comparison.
The residue and prime are read from a separate part of the
parameter so the table itself can be independent of the residue. -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qzero subst_qzero)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalFiniteSum (sum subst_sum)
open SpreadClassMass (sampleAt subst_sampleAt readPhase subst_readPhase torusSum subst_torusSum
  unitPhase subst_unitPhase supported unsupported selection)
open SpreadClassMass.Lines (phaseTrace)
open SpreadDualVolume (dimension upper support subst_dimension subst_upper subst_support)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace Phase

def label : PTm 1 := fstT (fstT (var 0))
def modulus : PTm 1 := sndT (fstT (var 0))
def lift (Z : PTm 2) : PTm 2 := inst2 Z (var 0) (sndT (var 1))

def tableLaw (Z : PTm 2) (p y : PTm n) :=
  inst2 Z zero y ≐ naturalPoint one ⋏ sum Z p y ≐ qzero

def samples (Y R Z : PTm 2) (G p x y i u z : PTm n) :=
  Fm.all (lt (var 0) (pred (Syn.shift p)) ⟶
    sampleAt Y conjugate R (Syn.shift G) (Syn.shift x) (Syn.shift y) (Syn.shift i) (var 0) ≐
    inst2 Z (rem (Syn.shift u * succ (var 0)) (Syn.shift p)) (Syn.shift z))

ipra_subst tableLaw
ipra_subst samples [Syn.subst_shift,Syn.shift_subst,rem,subst_ap2]

theorem label_at (u p y : PTm n) :
    Γ ⊢[PRAAx] inst1 label (pairT (pairT u p) y) ≐ u := by
  simp only [inst1,label,subst_fstT,Syn.subst_var,Matrix.cons_val_zero]
  ipra_pair_simp

theorem modulus_at (u p y : PTm n) :
    Γ ⊢[PRAAx] inst1 modulus (pairT (pairT u p) y) ≐ p := by
  simp only [inst1,modulus,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  ipra_pair_simp

theorem lift_at (Z : PTm 2) (i x y : PTm n) :
    Γ ⊢[PRAAx] inst2 (lift Z) i (pairT x y) ≐ inst2 Z i y := by
  ipra_eval [lift]
  exact congrInst2 Z (.eqRefl _) (snd_pair _ _)

theorem lift_law (Z : PTm 2) (p y x : PTm n) (h : Γ ⊢[PRAAx] tableLaw Z p y) :
    Γ ⊢[PRAAx] tableLaw (lift Z) p (pairT x y) := by
  refine .andI ((lift_at _ _ _ _).eqTrans h.andE₁) (Prf.eqTrans ?_ h.andE₂)
  ipra_qsum_congr [_hi]
  exact lift_at _ _ _ _

theorem table_read (Y R Z : PTm 2) (G p x y i u : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p)
    (hu : Γ ⊢[PRAAx] lt u p) (h : Γ ⊢[PRAAx] tableLaw Z p y)
    (e : Γ ⊢[PRAAx] samples Y R Z G p x y i u y) :
    Γ ⊢[PRAAx] readPhase p u (torusSum Y conjugate R G p x y i) (unitPhase p zero u) := by
  let z := pairT (pairT u p) y
  have d := label_at (Γ := Γ) u p y
  have q := modulus_at (Γ := Γ) u p y
  have prime : Γ ⊢[PRAAx] Primes.prime (inst1 modulus z) := by
    ipra_rw [q] using [Fermat.subst_prime]
    exact pr
  have law : Γ ⊢[PRAAx] tableLaw (lift Z) (inst1 modulus z) z := by
    ipra_rw [q] using [subst_tableLaw]
    exact lift_law _ _ _ _ h
  have a : Γ ⊢[PRAAx] samples Y R (lift Z) G (inst1 modulus z) x y i (inst1 label z) z := by
    ipra_rw [q,d] using [subst_samples]
    unfold samples z
    ipra_enter [hj] using [subst_sampleAt]
    exact (e.allOpen.wk.impE hj).eqTrans (lift_at _ _ _ _).eqSymm
  have result := supported Y conjugate R (lift Z) label modulus G x y i z prime
    (lt_congr d.eqSymm q.eqSymm hu) law.andE₁ law.andE₂
    (by simpa only [samples,Syn.shift,PTm.subst_pred] using a)
  ipra_rw [q,d] at result using [subst_readPhase,subst_unitPhase,subst_torusSum]
  exact result

#print axioms lift_law
#print axioms table_read

end Phase

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
