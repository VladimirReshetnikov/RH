import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderZerothTerminal

/-! The original zeroth geometric mass and its linear moment have
exact terminal corrections. They normalize the constant center and
harmonic-slope terms on the same window as the prime kernel. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothGeometricCharges

open_ipra
open LeanProofs.IPRA (inst2_shiftBody)
open GeometricMomentBoundary (forwardDifference pointwiseProduct weighted_boundary)
open SignedGammaGeometricWeights (geometricGrid weight)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def weightBody (grid : Grid) (horizon : PTm 1) : PTm 2 := (geometricGrid grid horizon).weight

def constantNumerator (grid : Grid) (horizon : PTm 1) (x : PTm n) : PTm n :=
  ap2 (sumF (weightBody grid horizon)) (scalarAt horizon x) x

def linearNumerator (grid : Grid) (horizon : PTm 1) (x : PTm n) : PTm n :=
  ap2 (sumF (pointwiseProduct (var 0) (weightBody grid horizon))) (scalarAt horizon x) x

def massDenominator (grid : Grid) (horizon : PTm 1) (x : PTm n) : PTm n :=
  num 9*pw (succ (scalarAt grid.denominator x)) (succ (scalarAt horizon x))

private theorem weight_at (grid : Grid) (horizon : PTm 1) (i x : PTm n) :
    inst2 (weightBody grid horizon) i x =
      weight i (scalarAt grid.denominator x) (scalarAt horizon x) := by
  simp only [weightBody,geometricGrid,weight,inst2,scalarAt,PTm.subst_mul,subst_ap2,PTm.subst_monus,
    PTm.subst_num,PTm.subst_succ,Syn.subst_subst,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

private theorem weight_ratio (i S H : PTm n) (hi : Γ ⊢[PRAAx] lt i H) :
    Γ ⊢[PRAAx] succ S*weight (succ i) S H ≐ S*weight i S H := by
  let L := monus H (succ i)
  have split : Γ ⊢[PRAAx] H ≐ i+succ L :=
    ((eq_add_of_le hi).eqTrans (succ_add i L)).eqTrans (add_succ i L).eqSymm
  have exponent : Γ ⊢[PRAAx] monus H i ≐ succ L := Common.monus_of_eq split
  have last : Γ ⊢[PRAAx] pw (succ S) (monus H i) ≐ pw (succ S) L*succ S :=
    (congrAp2 powF exponent (.eqRefl _)).eqTrans (pw_succ _ _)
  unfold weight
  exact (congrMul (.eqRefl _) (congrMul (congrMul (.eqRefl _) (pw_succ _ _)) (.eqRefl _))).eqTrans
    ((by ipra_ring : Γ ⊢[PRAAx] succ S*(num 9*(pw S i*S)*pw (succ S) L) ≐
      S*(num 9*pw S i*(pw (succ S) L*succ S))).eqTrans
      (congrMul (.eqRefl _) (congrMul (.eqRefl _) last.eqSymm)))

private theorem boundary (f : PTm 2) (grid : Grid) (horizon : PTm 1) (x : PTm n)
    (hMono : Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift (scalarAt horizon x)) ⟶
      le (inst2 f (var 0) (Syn.shift x)) (inst2 f (succ (var 0)) (Syn.shift x)))) :
    let S := scalarAt grid.denominator x
    let H := scalarAt horizon x
    let w := weightBody grid horizon
    let v := pointwiseProduct f w
    let u := pointwiseProduct (forwardDifference f) w
    let B := ap2 (sumF v) H x
    Γ ⊢[PRAAx] succ S*(B+inst2 v H x) ≐ S*B+S*ap2 (sumF u) H x+succ S*inst2 v zero x := by
  intro S H w v u B
  apply weighted_boundary w f (succ S) S H x ?_ hMono
  refine .allI (.impI ?_)
  let X := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (Syn.shift H) :: Γ.map Fm.shift
  have small : Δ ⊢[PRAAx] lt i (scalarAt horizon X) := by
    have h : Δ ⊢[PRAAx] lt i (Syn.shift H) := Prf.hyp0
    simpa only [H,scalarAt,Syn.shift,Syn.subst_subst,X] using h
  simpa only [X,i,Δ,S,H,w,weight_at,Syn.shift,scalarAt,Syn.subst_subst,PTm.subst_succ]
    using (weight_ratio i (scalarAt grid.denominator X) (scalarAt horizon X) small)

private theorem zero_weight (S H : PTm n) :
    Γ ⊢[PRAAx] weight zero S H ≐ num 9*pw (succ S) H := by
  unfold weight
  exact (congrMul (congrMul (.eqRefl _) (pw_zero S))
    (congrAp2 powF (monus_zero H) (.eqRefl _))).eqTrans (by ipra_ring)

private theorem final_weight (S H : PTm n) :
    Γ ⊢[PRAAx] weight H S H ≐ num 9*pw S H := by
  unfold weight
  exact (congrMul (.eqRefl _) ((congrAp2 powF (monus_self H) (.eqRefl _)).eqTrans (pw_zero _))).eqTrans
    (Common.mul_one_right _)

private theorem mass_denominator (grid : Grid) (horizon : PTm 1) (x : PTm n) :
    let S := scalarAt grid.denominator x
    let H := scalarAt horizon x
    Γ ⊢[PRAAx] succ S*(num 9*pw (succ S) H) ≐ massDenominator grid horizon x := by
  intro S H
  exact (by ipra_ring : Γ ⊢[PRAAx] succ S*(num 9*pw (succ S) H) ≐ num 9*(pw (succ S) H*succ S)).eqTrans
    (congrMul (.eqRefl _) (pw_succ _ _).eqSymm)

private theorem read_constant (w : PTm 2) (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (pointwiseProduct one w) i x ≐ inst2 w i x := by
  simp only [pointwiseProduct,inst2,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero]
  exact one_mul _

private theorem read_linear (w : PTm 2) (i x : PTm n) :
    inst2 (pointwiseProduct (var 0) w) i x = i*inst2 w i x := by
  simp only [pointwiseProduct,inst2,PTm.subst_mul,Syn.subst_var,Matrix.cons_val_zero]

private theorem read_forward (linear : Bool) (w : PTm 2) (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (pointwiseProduct (forwardDifference (if linear then var 0 else one)) w) i x ≐
      (if linear then inst2 w i x else zero) := by
  have read (f : PTm 2) :
      inst2 (pointwiseProduct (forwardDifference f) w) i x =
        monus (inst2 f (succ i) x) (inst2 f i x)*inst2 w i x := by
    simp only [pointwiseProduct,forwardDifference,inst2,PTm.subst_mul,PTm.subst_monus]
    exact congrArg (fun t => monus t (inst2 f i x)*inst2 w i x) (inst2_shiftBody f i x)
  cases linear
  · change Γ ⊢[PRAAx] inst2 (pointwiseProduct (forwardDifference one) w) i x ≐ zero
    rw [read]
    simp only [inst2,PTm.subst_succ,PTm.subst_zero]
    exact (congrMul (monus_self one) (.eqRefl _)).eqTrans (zero_mul _)
  · change Γ ⊢[PRAAx] inst2 (pointwiseProduct (forwardDifference (var 0)) w) i x ≐ inst2 w i x
    rw [read]
    simp only [inst2,Syn.subst_var,Matrix.cons_val_zero]
    exact (congrMul (Common.monus_of_eq (succ_eq_add_one i)) (.eqRefl _)).eqTrans (one_mul _)

/-- The original normalized zeroth geometric mass is exactly one
minus the original terminal geometric weight. -/
theorem constant_boundary (grid : Grid) (horizon : PTm 1) (x : PTm n) :
    let S := scalarAt grid.denominator x
    let H := scalarAt horizon x
    Γ ⊢[PRAAx] constantNumerator grid horizon x+succ S*(num 9*pw S H) ≐
      massDenominator grid horizon x := by
  intro S H
  let A := succ S
  let w := weightBody grid horizon
  let C := constantNumerator grid horizon x
  let W := num 9*pw S H
  let v := pointwiseProduct one w
  let u := pointwiseProduct (forwardDifference one) w
  have law := boundary (Γ := Γ) one grid horizon x (.allI (.impI (by
    simp only [inst2,PTm.subst_succ,PTm.subst_zero]
    exact le_refl _)))
  have first : Γ ⊢[PRAAx] ap2 (sumF v) H x ≐ C :=
    sum_congr_bounded _ _ _ _ H (.allI (.impI (read_constant w (var 0) (Syn.shift x))))
  have forward : Γ ⊢[PRAAx] ap2 (sumF u) H x ≐ zero :=
    sum_zero_of_bounded _ x H (.allI (.impI (read_forward false w (var 0) (Syn.shift x))))
  have last : Γ ⊢[PRAAx] inst2 v H x ≐ W :=
    (read_constant w H x).eqTrans ((weight_at grid horizon H x) ▸ final_weight S H)
  have head : Γ ⊢[PRAAx] inst2 v zero x ≐ num 9*pw A H :=
    (read_constant w zero x).eqTrans ((weight_at grid horizon zero x) ▸ zero_weight S H)
  have left : Γ ⊢[PRAAx] A*(ap2 (sumF v) H x+inst2 v H x) ≐ S*C+(C+A*W) :=
    (congrMul (.eqRefl _) (congrAdd first last)).eqTrans (by dsimp only [A]; ipra_ring)
  have right := congrAdd (congrAdd (congrMul (.eqRefl S) first) (congrMul (.eqRefl S) forward))
    (congrMul (.eqRefl A) head)
  apply add_left_cancel (a := S*C)
  exact left.eqSymm.eqTrans (law.eqTrans (right.eqTrans
    ((by ipra_ring : Γ ⊢[PRAAx] S*C+S*zero+A*(num 9*pw A H) ≐ S*C+A*(num 9*pw A H)).eqTrans
      (congrAdd (.eqRefl _) (mass_denominator grid horizon x)))))

/-- The original normalized linear moment is the scale minus the
exact terminal weight times the sum of the scale and horizon. -/
theorem linear_boundary (grid : Grid) (horizon : PTm 1) (x : PTm n) :
    let S := scalarAt grid.denominator x
    let H := scalarAt horizon x
    Γ ⊢[PRAAx] linearNumerator grid horizon x+succ S*(H+S)*(num 9*pw S H) ≐
      S*massDenominator grid horizon x := by
  intro S H
  let A := succ S
  let w := weightBody grid horizon
  let C := constantNumerator grid horizon x
  let L := linearNumerator grid horizon x
  let W := num 9*pw S H
  let v := pointwiseProduct (var 0) w
  let u := pointwiseProduct (forwardDifference (var 0)) w
  have law := boundary (Γ := Γ) (var 0) grid horizon x (.allI (.impI (by
    simp only [inst2,Syn.subst_var,Matrix.cons_val_zero]
    exact le_succ_self _)))
  have forward : Γ ⊢[PRAAx] ap2 (sumF u) H x ≐ C :=
    sum_congr_bounded _ _ _ _ H (.allI (.impI (read_forward true w (var 0) (Syn.shift x))))
  have last : Γ ⊢[PRAAx] inst2 v H x ≐ H*W := by
    rw [show v = pointwiseProduct (var 0) w from rfl,read_linear,weight_at]
    exact congrMul (.eqRefl _) (final_weight S H)
  have head : Γ ⊢[PRAAx] inst2 v zero x ≐ zero := by
    rw [show v = pointwiseProduct (var 0) w from rfl,read_linear]
    exact zero_mul _
  have left : Γ ⊢[PRAAx] A*(L+inst2 v H x) ≐ S*L+(L+A*H*W) :=
    (congrMul (.eqRefl _) (congrAdd (.eqRefl _) last)).eqTrans (by dsimp only [A]; ipra_ring)
  have right : Γ ⊢[PRAAx] S*L+S*ap2 (sumF u) H x+A*inst2 v zero x ≐ S*L+S*C :=
    (congrAdd (congrAdd (.eqRefl _) (congrMul (.eqRefl _) forward)) (congrMul (.eqRefl _) head)).eqTrans
      (by ipra_ring)
  have part : Γ ⊢[PRAAx] L+A*H*W ≐ S*C :=
    add_left_cancel (a := S*L) (left.eqSymm.eqTrans (law.eqTrans right))
  exact (by ipra_ring : Γ ⊢[PRAAx] L+A*(H+S)*W ≐ (L+A*H*W)+S*(A*W)).eqTrans
    ((congrAdd part (.eqRefl _)).eqTrans ((mul_add S C (A*W)).eqSymm.eqTrans
      (congrMul (.eqRefl _) (constant_boundary grid horizon x))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderZerothGeometricCharges
