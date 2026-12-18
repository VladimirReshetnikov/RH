import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeProjectionRatio

/-! # Combine four pointwise charges into a prime majorant

The two copies of the third factor occur inside the sum. The
hypotheses run through the factors first, while the comparison of
their total charges runs through primes first. -/

set_option autoImplicit false
set_option maxHeartbeats 990000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open Fermat (subst_prime)
open GRH.TerminalDeterminantProduct (primeMajorant)
open GRH.TerminalEmbeddingMean (total)
open GRH.TerminalEmbeddingSource (fees_at)
open GRH.TerminalGainFold (weighted)
open GRH.TerminalGainPrice (at_variable)
open GRH.SignedGammaWindowSelection.Grid (scalarAt)
open PolynomialBisection (zle_congr)
open Primes (prime)
open RationalDivision (reciprocal subst_reciprocal)
open RationalPrimeValuation (nonzero value)
open SignedBlocks (subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def belowAt (A B : ZB) (i N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
    zle (A.val (Syn.shift i) (pairT (var 0) (Syn.shift x)))
      (B.val (Syn.shift i) (pairT (var 0) (Syn.shift x))))

ipra_subst belowAt [Syn.shift_subst,Syn.subst_shift,subst_prime,subst_zle,ZB.subst_val]

def belowAtPrimes (A B : ZB) (m N x : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ belowAt A B (var 0) (Syn.shift N) (Syn.shift x))

ipra_subst belowAtPrimes [Syn.shift_subst,Syn.subst_shift,subst_belowAt]

private theorem at_prime {A B : ZB} {i N x p : PTm n}
    (h : Γ ⊢[PRAAx] belowAt A B i N x) (hi : Γ ⊢[PRAAx] lt p N)
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] zle (A.val i (pairT p x)) (B.val i (pairT p x)) := by
  ipra_elim h at p with [hi,hp] using [belowAt,subst_zle,ZB.subst_val]

theorem sum_at_prime {A B : ZB} {m N x p : PTm n}
    (h : Γ ⊢[PRAAx] belowAtPrimes A B m N x) (hi : Γ ⊢[PRAAx] lt p N)
    (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] zle (A.sum m (pairT p x)) (B.sum m (pairT p x)) := by
  apply ZB.sum_zle
  ipra_enter [hj] with [hi,hp] using [subst_prime]
  have t := h.allOpen.wk.impE hj
  exact at_prime t hi hp

def Family.finiteBody (A : Family) := weighted A.finite A.weight

def factorBody (A B C D : Family) :=
  A.finiteBody+B.finiteBody+C.finiteBody+C.finiteBody+D.finiteBody

def factorFees (A B C D : Family) (m : PTm 1) :=
  combine (combine (combine (A.feeSum m) (B.feeSum m) one) (C.feeSum m) two) (D.feeSum m) one

private theorem add_at (A B : ZB) (i x : PTm n) :
    ZT.toZ Γ ((A+B).val i x) = ZT.toZ Γ (A.val i x)+ZT.toZ Γ (B.val i x) := by
  change ZT.toZ Γ ((⟨addBody A.pos B.pos,addBody A.neg B.neg⟩ : ZB).val i x) = _
  simp only [ZB.toZ_val,inst2_addBody,Q.mk_add,map_add]
  ring

theorem factor_body_at (A B C D : Family) (i x : PTm n) :
    ZT.toZ Γ ((factorBody A B C D).val i x) =
      ZT.toZ Γ (A.finiteBody.val i x+B.finiteBody.val i x+
        ZT.ofNat two*C.finiteBody.val i x+D.finiteBody.val i x) := by
  simp only [factorBody,add_at,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat]
  ipra_simps
  ring

theorem factor_fees_at (A B C D : Family) (m : PTm 1) (p x : PTm n) :
    ZT.toZ Γ ((factorFees A B C D m).val p x) =
      ZT.toZ Γ ((factorBody A B C D).sum (scalarAt m x) (pairT p x)) := by
  simp only [factorFees,ZT.toZ_eq (combine_at _ _ _ _ _),ZT.toZ_add,ZT.toZ_mul,
    ZT.toZ_ofNat,Family.feeSum,fees_at,GRH.TerminalEmbeddingMean.total,Family.finiteBody,
    factorBody,ZB.toZ_sum_add,scalarAt,two,one,PTm.subst_succ,PTm.subst_zero]
  ipra_simps
  ring

variable {Δ : List (Fm PTm 1)} {m N : PTm 1}

private theorem scalar_shift (t : PTm 1) : scalarAt t (var 1 : PTm 2) = Syn.shift t := by
  have h := congrArg Syn.shift (at_variable t)
  simp only [Syn.shift,GRH.SignedGammaWindowSelection.Grid.subst_scalarAt,Syn.subst_var] at h
  exact h

theorem four_fees {A B C D Y : Family}
    (h : Δ ⊢[PRAAx] belowAtPrimes Y.finiteBody (factorBody A B C D) m N (var 0)) :
    Δ ⊢[PRAAx] primeMajorant (Y.feeSum m) (factorFees A B C D m) N := by
  unfold primeMajorant
  ipra_enter [hi,hp] with [h] using [subst_belowAtPrimes]
  unfold Family.feeSum
  rw [fees_at,scalar_shift]
  have eq := factor_fees_at (Γ := prime (var 0) :: lt (var 0) (Syn.shift N) :: Δ.map Fm.shift)
    A B C D m (var 0) (var 1)
  rw [scalar_shift] at eq
  exact zle_congr rfl eq.symm (sum_at_prime h hi hp)

namespace Projection

def ratioGuards (a x u : PTm 2) (m N : PTm 1) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶ prime (var 0) ⟶
      let i := var 1
      let z := pairT (var 0) (var 2)
      le one (inst2 a i z) ⋏ nonzero (inst2 x i z) ⋏ nonzero (inst2 u i z)))

theorem ratio_majorant (A : Projection 2) (a x u : PTm 2) {d : PTm 1}
    (image : Δ ⊢[PRAAx] A.tests m N d)
    (guard : Δ ⊢[PRAAx] ratioGuards a x u m N) :
    Δ ⊢[PRAAx] primeMajorant ((finiteValues (A.ratio a x)).feeSum m)
      (factorFees (finiteValues x) (finiteValues A.scalar) (finiteValues (reciprocal u))
        (finiteValues (A.residual u)) m) N := by
  apply four_fees
  unfold belowAtPrimes belowAt
  ipra_enter [hi]
  have t := image.allOpen.wk.impE hi
  have n := guard.allOpen.wk.impE hi
  refine .allI (.impI (.impI ?_))
  have g := (n.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0
  have h := (t.allOpen.wk.wk.impE Prf.hyp1).impE Prf.hyp0
  have r := (four_factors Prf.hyp0 h g.andE₁ g.andE₂.andE₁ g.andE₂.andE₂).andE₂.andE₂
  refine zle_congr ?_ ?_ r
  · rw [Family.finiteBody,ZT.toZ_eq (finiteValues_at _ _ _ _),ratio_at]
  · rw [factor_body_at]
    simp only [Family.finiteBody,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_eq (finiteValues_at _ _ _ _),
      scalar_at,residual_at]
    rw [show inst2 (reciprocal u) (var 1) (pairT (var 0) (var 2) : PTm 3) =
      reciprocal (inst2 u (var 1) (pairT (var 0) (var 2))) from subst_reciprocal _ _]

#print axioms ratio_majorant

end Projection
end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
