import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianTensorGrid
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums

/-! Each real coordinate has an independent sign. The signed grid uses
both halves as addresses, so the same points can carry a non-even jet.
The even Gaussian's exact mass agrees with the symmetric pair fold. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianSignedGrid

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCompactRiemannName (sampleBody sampleData quadrature)
open GaussianEvenMomentSymmetricGrid (evaluatorF momentData symmetricGrid symmetric_grid_at)
open GaussianRationalFiniteProduct (offset_at product_congr_bounded)
open GaussianRationalFiniteSum (sum sum_multiply sum_index_congr termsEqual)
open GaussianRationalFubini (row row_body_at rowSumBody row_sum_body_at row_sum_at)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalTupleExpansion (tupleSum expansion_total)
open TerminalSchurGaussianTensorGrid (axisBody axisData tensorBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A signed panel index has sign quo(i,M) and original panel rem(i,M). -/
def panel (M i : PTm n) := rem i M
def sign (M i : PTm n) := quo i M
def data (M x : PTm n) := pairT M x
def positiveBody : PTm 2 := GaussianRationalFiniteSum.multiplyBody (sampleBody (evaluatorF false))
def signedBody : PTm 2 := inst2 positiveBody (panel (fstT (var 1)) (var 0)) (sndT (var 1))
def lift (f : PTm 2) : PTm 3 := inst2 f (var 1) (var 2)
abbrev signedTensorBody : PTm 3 := lift signedBody

ipra_subst panel [rem,subst_ap2]
ipra_subst sign [quo,subst_ap2]
ipra_subst data

theorem address (M i : PTm n) (hM : Γ ⊢[PRAAx] le one M) (hi : Γ ⊢[PRAAx] lt i (two*M)) :
    Γ ⊢[PRAAx] i ≐ M*sign M i+panel M i ⋏ lt (sign M i) two ⋏ lt (panel M i) M := by
  have hm := Common.pos_of_one_le hM
  have qr := div_mod_at (x := i) hm
  have hb : Γ ⊢[PRAAx] lt (sign M i) two := Division.quo_lt_of_lt_mul hm
    (lt_congr (.eqRefl _) (mul_comm two M) hi)
  exact .andI qr.andE₁ (.andI hb qr.andE₂)

/-- Both spelled-out sign halves read the same original panel. -/
theorem address_halves (M i : PTm n) (hM : Γ ⊢[PRAAx] le one M) (hi : Γ ⊢[PRAAx] lt i M) :
    Γ ⊢[PRAAx] sign M i ≐ zero ⋏ panel M i ≐ i ⋏
      sign M (M+i) ≐ one ⋏ panel M (M+i) ≐ i := by
  have hm := Common.pos_of_one_le hM
  have lo := Division.div_mod_of_lt hm hi
  have high := div_mod_unique_at (q := one) hm (by ipra_ring : _ ⊢[PRAAx] M+i ≐ M*one+i) hi
  exact .andI lo.andE₁ (.andI lo.andE₂ (.andI high.andE₁ high.andE₂))

theorem signed_at (M i x : PTm n) :
    Γ ⊢[PRAAx] inst2 signedBody i (data M x) ≐ inst2 positiveBody (panel M i) x := by
  have read : inst2 signedBody i (data M x) = inst2 positiveBody
      (panel (fstT (data M x)) i) (sndT (data M x)) := by
    simp only [signedBody,inst2,Syn.subst_subst]
    congr 1
    funext j
    fin_cases j <;> simp
  rw [read]
  exact congrInst2 positiveBody (congrAp2 remF (.eqRefl i) (fst_pair M x)) (snd_pair M x)

private theorem lift_at (f : PTm 2) (i j x : PTm n) : inst3 (lift f) i j x = inst2 f j x := by
  simp only [lift,inst2,inst3,Syn.subst_subst]
  congr 1
  funext k
  fin_cases k <;> rfl

private theorem lift_row (f : PTm 2) (i M x : PTm n) : Γ ⊢[PRAAx] row (lift f) i M x ≐ sum f M x := by
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold termsEqual
  ipra_enter [_inside]
  refine (congrInst3 (lift f) (fst_pair _ _) (.eqRefl _) (snd_pair _ _)).eqTrans ?_
  rw [lift_at]
  exact .eqRefl _

/-- The sum over the signed axis is the original symmetric quadrature. -/
theorem axis_sum (p M a C E c d : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] sum signedBody (two*M) (data M (axisData p M a C E c d)) ≐ symmetricGrid p M a C E zero c d := by
  let x := axisData p M a C E c d
  let z := data M x
  have cut := GaussianRationalMatrixFiniteSums.sum_split (Γ := Γ) signedBody M M z
  have lo : Γ ⊢[PRAAx] sum signedBody M z ≐ sum positiveBody M x := by
    apply GaussianRationalFiniteSum.sum_congr_bounded
    unfold termsEqual
    ipra_enter [inside] with [hM] using [x,z,subst_data,TerminalSchurGaussianTensorGrid.subst_axisData]
    have adr := (address_halves (Syn.shift M) (var 0) hM inside).andE₂.andE₁
    refine (signed_at (Syn.shift M) (var 0) _).eqTrans ?_
    exact congrInst2 positiveBody adr (.eqRefl _)
  have hi : Γ ⊢[PRAAx] sum (offB signedBody) M (pairT M z) ≐ sum positiveBody M x := by
    apply GaussianRationalFiniteSum.sum_congr_bounded
    unfold termsEqual
    ipra_enter [inside] with [hM] using [x,z,subst_data,TerminalSchurGaussianTensorGrid.subst_axisData]
    have adr := (address_halves (Syn.shift M) (var 0) hM inside).andE₂.andE₂.andE₂
    refine (offset_at signedBody (Syn.shift M) (var 0) _).eqTrans ?_
    refine (signed_at (Syn.shift M) (Syn.shift M+var 0) _).eqTrans ?_
    exact congrInst2 positiveBody adr (.eqRefl _)
  have sample : Γ ⊢[PRAAx] sum positiveBody M x ≐ quadrature (evaluatorF false) p M a C E (momentData zero c d) :=
    sum_multiply _ _ _ _
  have split : Γ ⊢[PRAAx] sum signedBody (two*M) z ≐ sum signedBody (M+M) z :=
    sum_index_congr signedBody (by ipra_ring) (.eqRefl _)
  exact split.eqTrans (cut.eqTrans ((qadd_congr (lo.eqTrans sample) (hi.eqTrans sample)).eqTrans
    (symmetric_grid_at p M a C E zero c d).eqSymm))

/-- Refining to one independent sign per real coordinate preserves the
exact original finite box mass at the same quadrature and name clocks. -/
theorem tensor (p M a C E c d D : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] tupleSum signedTensorBody (two*M) D (data M (axisData p M a C E c d)) ≐
      tupleSum tensorBody M D (axisData p M a C E c d) := by
  let x := axisData p M a C E c d
  let z := data M x
  let r := two*M
  refine (expansion_total signedTensorBody r D z).eqSymm.eqTrans (?_ : Γ ⊢[PRAAx] _)
  refine (product_congr_bounded (rowSumBody signedTensorBody) (rowSumBody tensorBody) D
    (pairT r z) (pairT M x) ?_).eqTrans (expansion_total tensorBody M D x)
  unfold termsEqual
  ipra_enter [_inside] with [hM] using [x,z,r,subst_data,TerminalSchurGaussianTensorGrid.subst_axisData]
  rw [← row_sum_body_at,← row_sum_body_at]
  let s (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let M' := s M
  let x' := axisData (s p) M' (s a) (s C) (s E) (s c) (s d)
  let z' := data M' x'
  have signed := (row_sum_at signedTensorBody i (two*M') z').eqTrans
    ((lift_row signedBody i (two*M') z').eqTrans (axis_sum (s p) M' (s a) (s C) (s E) (s c) (s d) hM))
  let Δ := lt i (s D) :: Γ.map Fm.shift
  have original := (row_sum_at (Γ := Δ) tensorBody i M' x').eqTrans
    ((lift_row axisBody i M' x').eqTrans (TerminalSchurGaussianTensorGrid.axis_sum (s p) M' (s a) (s C) (s E) (s c) (s d)))
  exact signed.eqTrans original.eqSymm

#print axioms tensor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianSignedGrid
