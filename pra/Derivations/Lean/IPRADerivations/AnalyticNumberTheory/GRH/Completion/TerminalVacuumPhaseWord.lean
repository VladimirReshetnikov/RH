import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumTorusCycles
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Core.OrderTactics

/-! Compare the exact product of the individual basis phases on a
torsion word with the original single root sample at its dot exponent.
All root operands use the same finite phase observation. -/

set_option autoImplicit false
set_option maxHeartbeats 300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumPhaseWord

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono_same)
open GaussianRationalFiniteProduct (product_succ product_zero)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded subst_distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalTupleExpansion (choiceProduct choiceBody choiceData choice_body_at)
open CharacterCyclicRootMultiplication (cyclicProductBudget cyclic_root_product)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootWrappedProduct (root_sample_bounded)
open TerminalVacuumTorusCycles (tensorBody tensor_term_at term subst_data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (P w r : PTm n) := pairT P (pairT w r)
def exponentBody : PTm 2 :=
  entry (fstT (sndT (var 1))) (var 0)*digit (fstT (var 1)) (sndT (sndT (var 1))) (var 0)
def exponent (P D w r : PTm n) := ap2 (sumF exponentBody) D (data P w r)
def reference (p P D w r : PTm n) := rootSample p P (rem (exponent P D w r) P)
def actual (p P D w r : PTm n) :=
  choiceProduct tensorBody P D r (TerminalVacuumTorusCycles.data p P w)
def cap : PTm n := pw (num 3) (num 8)
def allowance (D : PTm n) := cyclicProductBudget*D*pw cap D

ipra_subst data
ipra_subst exponent
ipra_subst reference [subst_exponent,subst_rootSample,rem]
ipra_subst actual [GaussianRationalTupleExpansion.subst_choiceProduct,subst_data,TerminalVacuumTorusCycles.subst_data]
ipra_subst allowance [cap,cyclicProductBudget,CharacterRootWrappedProduct.wrapBudget,
  CharacterRootPhaseCutoffs.productBudget,pw,PTm.subst_num,two]

/-- A live exponent summand is the corresponding coordinate product. -/
theorem exponent_at (P w r i : PTm n) :
    Γ ⊢[PRAAx] inst2 exponentBody i (data P w r) ≐ entry w i*digit P r i := by
  simp only [exponentBody,inst2,subst_digit,subst_entry,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_mul]
  unfold data
  have fields := snd_pair (Γ := Γ) P (pairT w r)
  ipra_congr (entry (var 0) (var 1)*digit (var 2) (var 3) (var 1) : PTm 4)
    with [(congrFst fields).eqTrans (fst_pair _ _),.eqRefl i,fst_pair _ _,
      (congrSnd fields).eqTrans (snd_pair _ _)] using [subst_entry,subst_digit]

private theorem root_congr (p P : PTm n) {i j : PTm n} (eq : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] rootSample p P i ≐ rootSample p P j := by
  ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl p,.eqRefl P,eq] using [subst_rootSample]

private theorem zero_reference (p P w r : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] reference p P zero w r ≐ GaussianRationalReciprocal.qone := by
  have eq := (congrAp2 (Γ := Γ) remF (sum_zero exponentBody (data P w r)) (.eqRefl P)).eqTrans (rem_zero P)
  exact (root_congr p P eq).eqTrans (CharacterCyclicRootMultiplication.root_at_zero p P hP)

private theorem step_allowance (D : PTm n) :
    Γ ⊢[PRAAx] le (cap*allowance D+cyclicProductBudget) (allowance (succ D)) := by
  let B : PTm n := cap
  let L : PTm n := cyclicProductBudget
  let R := pw B (succ D)
  have h₃ : Γ ⊢[PRAAx] le one (num 3) := by ipra_le!
  have hB : Γ ⊢[PRAAx] le one B := pw_one_le h₃ (num 8)
  have hR : Γ ⊢[PRAAx] le one R := pw_one_le hB (succ D)
  have price : Γ ⊢[PRAAx] cap*allowance D+L ≐ L*D*R+L := by
    unfold allowance
    change Γ ⊢[PRAAx] B*(L*D*pw B D)+L ≐ L*D*R+L
    exact (by ipra_ring : Γ ⊢[PRAAx] B*(L*D*pw B D)+L ≐ L*D*(pw B D*B)+L).eqTrans
      (congrAdd (congrMul (.eqRefl _) (pw_succ B D).eqSymm) (.eqRefl _))
  exact le_congr price.eqSymm (by dsimp only [allowance,L,R,B]; ipra_ring)
    (add_le_add_left (L*D*R) (le_congr (Common.mul_one_right L) (.eqRefl _) (mul_le_mul_left L hR)))

private theorem step (p P D w r s : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p)
    (prior : Γ ⊢[PRAAx] distanceBounded (actual p P D w r) (reference p P D w r) (allowance D) (unit s)) :
    Γ ⊢[PRAAx] distanceBounded (actual p P (succ D) w r) (reference p P (succ D) w r) (allowance (succ D)) (unit s) := by
  let y := TerminalVacuumTorusCycles.data p P w
  let T := entry w D*digit P r D
  let K := exponent P D w r
  let a := rootSample p P (rem K P)
  let b := rootSample p P (rem T P)
  let u := actual p P D w r
  let U := unit s
  have hU := unit_positive (Γ := Γ) s
  have pos := Common.pos_of_one_le hP
  have hr := (div_mod_at (x := K) pos).andE₂
  have ht := (div_mod_at (x := T) pos).andE₂
  have next := (sum_succ' (Γ := Γ) exponentBody D (data P w r)).eqTrans
    (congrAdd (.eqRefl K) (exponent_at P w r D))
  have both : Γ ⊢[PRAAx] rem (rem K P+rem T P) P ≐ rem (exponent P (succ D) w r) P :=
    (rem_add_congr pos (Division.rem_idempotent pos) (Division.rem_idempotent pos)).eqTrans
      (congrAp2 remF next.eqSymm (.eqRefl _))
  have read := (choice_body_at (Γ := Γ) tensorBody P r y D).eqTrans
    (tensor_term_at p P w D (digit P r D))
  have actualNext : Γ ⊢[PRAAx] actual p P (succ D) w r ≐ qmul u b :=
    (product_succ (choiceBody tensorBody) D (choiceData P r y)).eqTrans
      (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) read)
  have transported := distance_mul_left_one hU (root_sample_bounded p P (rem T P) hP (le_of_lt ht)) prior
  have first := distance_congr ((qmul_commutative b u).eqTrans actualNext.eqSymm) (qmul_commutative b a)
    (.eqRefl _) (.eqRefl _) transported
  have final := distance_congr (.eqRefl _) (root_congr p P both) (.eqRefl _) (.eqRefl _)
    (cyclic_root_product p P (rem K P) (rem T P) s hP hr ht hp)
  exact distance_radius_mono_same hU (step_allowance D)
    (distance_triangle_same _ _ _ _ _ _ hU first final)

/-- The actual finite tensor phase is close to the original single
root sample whose frequency is the dot exponent of the radix word. -/
theorem compare (p P D w r s : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) :
    Γ ⊢[PRAAx] distanceBounded (actual p P D w r) (reference p P D w r) (allowance D) (unit s) := by
  ipra_induct_upto D using [subst_actual,subst_reference,subst_allowance,subst_distanceBounded,
    GaussianCoefficientNameBounds.subst_unit,CharacterRootPhaseCutoffs.subst_phasePrecisionFloor]
  · have actualZero : Γ ⊢[PRAAx] actual p P zero w r ≐ GaussianRationalReciprocal.qone := product_zero _ _
    have radixZero : Γ ⊢[PRAAx] allowance (zero : PTm n) ≐ zero := by unfold allowance; ipra_ring
    exact distance_congr actualZero.eqSymm (zero_reference p P w r hP).eqSymm radixZero.eqSymm (.eqRefl _)
      (distance_refl_zero _ _ (unit_positive s))
  · let S (x : PTm n) := Syn.shift x
    let i : PTm (n+1) := var 0
    let previous := distanceBounded (actual (S p) (S P) i (S w) (S r))
      (reference (S p) (S P) i (S w) (S r)) (allowance i) (unit (S s))
    let Δ := lt i (S D) :: previous :: Γ.map Fm.shift
    have hPs : Δ ⊢[PRAAx] le one (S P) := (Order.shift_one_le hP).wk.wk
    have hps : Δ ⊢[PRAAx] le (phasePrecisionFloor (S s)) (S p) := by
      simpa only [Δ,S,Fm.shift,Syn.shift,subst_le,CharacterRootPhaseCutoffs.subst_phasePrecisionFloor]
        using hp.shift.wk.wk (ψ := lt i (S D))
    have shifted : Syn.shift (unit s) = unit (S s) := by simp only [S,Syn.shift,GaussianCoefficientNameBounds.subst_unit]
    rw [shifted]
    exact step (S p) (S P) i (S w) (S r) (S s) hPs hps Prf.hyp1

#print axioms compare

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumPhaseWord
