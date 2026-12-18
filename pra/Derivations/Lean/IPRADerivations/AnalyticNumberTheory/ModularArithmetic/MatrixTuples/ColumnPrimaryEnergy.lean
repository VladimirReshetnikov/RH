import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrimaryPairs

/-! # Exact norm transfer for the full primary transform

Write L = p^N − 1 and G = |GL(N,p)|. Summing over all L exponents,
the degree d counts the copies of a polynomial and its primary
norm contributes N/d. Their product is independent of d. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField (size subst_size)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (survivors subst_survivors)
open LeanProofs.IPRA.Foundations.SignedFiberSquares (sizes energy scaledRows norm)
open LeanProofs.IPRA.Foundations.SignedGram (square square_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {D W : PTm 2} {p N z i : PTm n} {c : ZB}

theorem row_squares (D W : PTm 2) (c : ZB) (p N z i G : PTm n) :
    let x := data p N z
    ZT.toZ Γ ((square (table D W c).rowBody).sum G (pairT i x)) =
      ZT.toZ Γ (ZT.sq (c.val i (size p N))) *
        ZT.toZ Γ ((square primary).sum G (primaryData p N (inst2 D i x) (inst2 W i x))) := by
  apply ZB.toZ_sum_scale
  ipra_enter [_hg] using [ZT.subst_sq,ZB.subst_val,subst_size,subst_data,subst_primaryData,subst_inst2]
  apply ZT.derive
  rw [square_at,square_at,ZT.toZ_sq,ZT.toZ_eq (ZB3.rowBody_val _ _ _ _),
    ZT.toZ_eq (table_at _ _ _ _ _ _ _ _)]
  simp only [term,ZT.toZ_mul,ZT.toZ_sq,_root_.mul_pow]

theorem row_energy (c : ZB) (h : Γ ⊢[PRAAx] components D W p N z)
    (hi : Γ ⊢[PRAAx] lt i (size p N)) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (size p N) * energy D (table D W c) (survivors p N one) (data p N z) i)
      (ZT.ofNat (N * survivors p N one) * ZT.sq (c.val i (size p N))) := by
  have a := components_at h hi
  have e := a.andE₂.andE₂.andE₂
  have b := ZT.toZ_eq (primary_squares a.andE₁ a.andE₂.andE₁ a.andE₂.andE₂.andE₁ e)
  have r : Γ ⊢[PRAAx] N * survivors p N one ≐
      inst2 D i (data p N z) * (quo N (inst2 D i (data p N z)) * survivors p N one) :=
    (congrMul e (.eqRefl _)).eqTrans (mul_assoc _ _ _)
  apply ZT.derive
  unfold energy
  rw [ZT.toZ_mul,ZT.toZ_mul,row_squares,ZT.toZ_mul,ZT.toZ_ofNat (N * _),natEq r,
    Q.mk_mul,map_mul,← ZT.toZ_ofNat,← ZT.toZ_ofNat,← b,ZT.toZ_mul]
  unfold size
  ring

theorem transform_norm (hn : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] components D W p N z) (a : Γ ⊢[PRAAx] constantOn D W c p N z)
    (s : Γ ⊢[PRAAx] sizes (tag D W) D (size p N) (data p N z)) :
    Γ ⊢[PRAAx] ZT.eq (ZT.ofNat (size p N) *
      (square (table D W c).cols).sum (survivors p N one) (arguments p N z))
      (ZT.ofNat (N * survivors p N one) * (square c).sum (size p N) (size p N)) := by
  refine norm s (table_tests hn h a) ?_
  unfold scaledRows
  ipra_enter [hi] with [h] using [subst_size,subst_survivors,subst_data,subst_components,
    LeanProofs.IPRA.Foundations.SignedFiberSquares.subst_energy,ZT.subst_eq,ZT.subst_mul,
    ZT.subst_ofNat,ZT.subst_sq,ZB.subst_val]
  exact row_energy c h hi

#print axioms row_energy
#print axioms transform_norm

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
