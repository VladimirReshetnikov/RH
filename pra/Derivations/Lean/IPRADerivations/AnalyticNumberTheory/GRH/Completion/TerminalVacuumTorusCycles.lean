import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterAdditiveCycleCancellation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalTupleExpansion
import IPRADerivations.Analysis.Gamma.EulerProducts.Factorials.GaussianGammaFactorialValues
import IPRADerivations.Core.InductTactics
import IPRADerivations.Foundations.MasterCertificate

/-! Factor the finite additive phase on a torsion coordinate box over
its basis coordinates. This computes Fourier sums over the actual radix
words of the quotient rather than introducing a variable-arity sum. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTorusCycles

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalFiniteProduct (qprod product_congr_bounded)
open GaussianRationalFiniteSum (sum sum_congr_bounded termsEqual)
open GaussianRationalFubini (row rowSumBody row_sum_at)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalTupleExpansion (tupleSum expansion_total)
open CharacterAdditiveCycleCancellation (additiveCycle identity_additive_cycle)
open CharacterRootObservation (rootSample subst_rootSample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (p P w : PTm n) := pairT p (pairT P w)
def term (p P k j : PTm n) := rootSample p P (rem (k*j) P)

ipra_subst term [rem,subst_rootSample]

def tensorBody : PTm 3 :=
  term (fstT (var 2)) (fstT (sndT (var 2))) (entry (sndT (sndT (var 2))) (var 0)) (var 1)

def axisBody : PTm 2 :=
  additiveCycle (fstT (var 1)) (fstT (sndT (var 1))) (entry (sndT (sndT (var 1))) (var 0))

def cycle (p P D w : PTm n) := tupleSum tensorBody P D (data p P w)

ipra_subst data
private theorem subst_cycle {m : ℕ} (σ : Fin n → PTm m) (p P k : PTm n) :
    Syn.subst σ (additiveCycle p P k) =
      additiveCycle (Syn.subst σ p) (Syn.subst σ P) (Syn.subst σ k) := by
  simp only [additiveCycle,GaussianRationalFiniteSum.subst_sum,CharacterAdditiveCycleCancellation.subst_data]

private theorem tensor_at (p P w i j : PTm n) :
    Γ ⊢[PRAAx] inst3 tensorBody i j (data p P w) ≐
      inst2 CharacterAdditiveCycleCancellation.body j (CharacterAdditiveCycleCancellation.data p P (entry w i)) := by
  have right : Γ ⊢[PRAAx] inst2 CharacterAdditiveCycleCancellation.body j
      (CharacterAdditiveCycleCancellation.data p P (entry w i)) ≐ term p P (entry w i) j :=
    CharacterAdditiveCycleCancellation.row_at p P (entry w i) j
  refine Prf.eqTrans ?_ right.eqSymm
  simp only [tensorBody,inst3,subst_term,subst_fstT,subst_sndT,subst_entry,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  have h := snd_pair (Γ := Γ) p (pairT P w)
  unfold data
  ipra_congr (term (var 0) (var 1) (entry (var 2) (var 3)) (var 4) : PTm 5)
    with [fst_pair _ _,(congrFst h).eqTrans (fst_pair _ _),(congrSnd h).eqTrans (snd_pair _ _),
      .eqRefl i,.eqRefl j] using [subst_term]

/-- Read one literal coordinate phase at the raw word digit. -/
theorem tensor_term_at (p P w i j : PTm n) :
    Γ ⊢[PRAAx] inst3 tensorBody i j (data p P w) ≐ term p P (entry w i) j :=
  (tensor_at p P w i j).eqTrans (CharacterAdditiveCycleCancellation.row_at p P (entry w i) j)

theorem axis_at (p P w i : PTm n) :
    Γ ⊢[PRAAx] inst2 axisBody i (data p P w) ≐ additiveCycle p P (entry w i) := by
  simp only [axisBody,inst2,subst_cycle,subst_fstT,subst_sndT,subst_entry,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have h := snd_pair (Γ := Γ) p (pairT P w)
  unfold data
  ipra_congr (additiveCycle (var 0) (var 1) (entry (var 2) (var 3)) : PTm 4)
    with [fst_pair _ _, (congrFst h).eqTrans (fst_pair _ _),
      (congrSnd h).eqTrans (snd_pair _ _),.eqRefl i] using [subst_cycle]

private theorem row_at (p P w i : PTm n) :
    Γ ⊢[PRAAx] row tensorBody i P (data p P w) ≐ additiveCycle p P (entry w i) := by
  unfold row additiveCycle
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold termsEqual
  ipra_enter [_panel] using [subst_data]
  let S (a : PTm n) := Syn.shift a
  let j : PTm (n+1) := var 0
  exact (congrInst3 tensorBody (fst_pair (S i) (data (S p) (S P) (S w))) (.eqRefl j)
    (snd_pair (S i) (data (S p) (S P) (S w)))).eqTrans (tensor_at (S p) (S P) (S w) (S i) j)

/-- The additive character sum over all radix words is the finite
product of the one-coordinate sums at its actual frequencies. -/
theorem factor (p P D w : PTm n) :
    Γ ⊢[PRAAx] cycle p P D w ≐ qprod axisBody D (data p P w) := by
  refine (expansion_total tensorBody P D (data p P w)).eqSymm.eqTrans ?_
  unfold GaussianRationalTupleExpansion.rowProduct
  apply product_congr_bounded
  unfold termsEqual
  ipra_enter [_index] using [subst_data]
  rw [← GaussianRationalFubini.row_sum_body_at]
  exact (row_sum_at tensorBody (var 0) (Syn.shift P) (data (Syn.shift p) (Syn.shift P) (Syn.shift w))).eqTrans
    ((row_at (Syn.shift p) (Syn.shift P) (Syn.shift w) (var 0)).eqTrans
      (axis_at (Syn.shift p) (Syn.shift P) (Syn.shift w) (var 0)).eqSymm)

def trivialFrequencies (P D w : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift D) ⟶ (rem (entry (Syn.shift w) (var 0)) (Syn.shift P) ≐ zero))

private theorem natural_power (P D : PTm n) :
    Γ ⊢[PRAAx] qprod (var 1) D (naturalPoint P) ≐ naturalPoint (pw P D) := by
  ipra_induct_upto D using [GaussianRationalFiniteProduct.subst_qprod,GaussianRationalNaturalScale.subst_naturalPoint,
    pw,subst_ap2]
  · refine (GaussianRationalFiniteProduct.product_zero _ _).eqTrans ?_
    exact GaussianGammaFactorialValues.natural_one.eqSymm.eqTrans
      (GaussianGammaFactorialValues.natural_congr (pw_zero P).eqSymm)
  · let k : PTm (n+1) := var 0
    let B := Syn.shift P
    let z := naturalPoint B
    let ih := qprod (var 1 : PTm 2) k z ≐ naturalPoint (pw B k)
    let Δ := lt k (Syn.shift D) :: ih :: Γ.map Fm.shift
    have before : Δ ⊢[PRAAx] ih := Prf.hyp1
    have step := GaussianRationalFiniteProduct.product_succ (Γ := Δ) (var 1) k z
    have pushed := (GaussianGammaFactorialValues.natural_product (Γ := Δ) (pw B k) B).eqTrans
      (GaussianGammaFactorialValues.natural_congr (pw_succ B k).eqSymm)
    have shiftPoint : Syn.shift (naturalPoint P) = naturalPoint B := by
      simp only [B,Syn.shift,GaussianRationalNaturalScale.subst_naturalPoint]
    rw [shiftPoint]
    exact step.eqTrans ((GaussianRationalSyntheticDivision.qmul_congr before (.eqRefl z)).eqTrans pushed)

/-- On the diagonal, including the empty coordinate list, the literal
Fourier sum is precisely the number of words in the torsion quotient. -/
theorem diagonal (p P D w : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hz : Γ ⊢[PRAAx] trivialFrequencies P D w) :
    Γ ⊢[PRAAx] cycle p P D w ≐ naturalPoint (pw P D) := by
  refine (factor p P D w).eqTrans ?_
  refine (product_congr_bounded axisBody (var 1) D (data p P w) (naturalPoint P) ?_).eqTrans (natural_power P D)
  unfold termsEqual
  unfold trivialFrequencies at hz
  ipra_enter [index] with [hP,hz] using [subst_data,GaussianRationalNaturalScale.subst_naturalPoint,rem,subst_entry]
  let S (a : PTm n) := Syn.shift a
  let i : PTm (n+1) := var 0
  let Δ := lt i (S D) :: Γ.map Fm.shift
  have drop (a : PTm n) : Syn.subst (Syn.inst i)
      (Syn.subst (Syn.up (fun k : Fin n => var k.succ)) (Syn.subst (fun k : Fin n => var k.succ) a)) = S a :=
    (congrArg (Syn.subst (Syn.inst i)) (Syn.subst_up_shift (fun k : Fin n => var k.succ) a)).trans
      (Syn.subst_inst_shift i (S a))
  have z : Δ ⊢[PRAAx] rem (entry (S w) i) (S P) ≐ zero := by
    ipra_elim hz at i with [index] using [Δ,S,i,Syn.shift,rem,subst_entry,drop]
  exact (axis_at (S p) (S P) (S w) i).eqTrans
    (identity_additive_cycle (S p) (S P) (entry (S w) i) hP z)

#print axioms factor
#print axioms diagonal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumTorusCycles
