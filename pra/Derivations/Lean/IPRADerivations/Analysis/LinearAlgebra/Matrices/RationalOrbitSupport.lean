import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFiberProjector
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleFactors

/-! # Support of the complementary two-sided ideal

Every translate of a column supported in one factor fiber is again
supported in a fiber. For each translated column we mark whether its
fiber meets the rank zero fiber by evaluating the translated label
at the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total args subst_total subst_args total_pos permutes_ranks factor factor_at factor_zero
    factor_cancel factor_congr factorRank)
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalPermutationSum (range_at)
open RationalArgmin (subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalFiberProjector (rowSupport fibers fibers_at subst_fibers indicator indicator_at
  complement_supported)
open RationalGaussianEmbedding (subst_scalarZero)
open RationalIndependentColumns (complement)
open RationalMatrixAlgebra
open RationalMatrixFamilies (supportedOn rowBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f i a b S r w : PTm n} {col : PTm 2}

private def mark (side : Bool) (col : PTm 2) : PTm 2 :=
  let N := fstT (var 1)
  let u := fstT (sndT (var 1))
  let w := sndT (sndT (var 1))
  let j := var 0
  let h := orbitIndex u zero (rem (quo j N) N) (rem j N)
  isEq (inst2 (factor side) h u) (inst2 col (quo (quo j N) N) w)

private theorem mark_at (side : Bool) (col : PTm 2) (N u w j : PTm n) :
    Γ ⊢[PRAAx] inst2 (mark side col) j (pairT N (pairT u w)) ≐
      isEq (inst2 (factor side) (orbitIndex u zero (rem (quo j N) N) (rem j N)) u)
        (inst2 col (quo (quo j N) N) w) := by
  change Γ ⊢[PRAAx] Syn.subst ![j,pairT N (pairT u w)] (mark side col) ≐ _
  simp only [mark,subst_isEq,subst_inst2,subst_orbitIndex,subst_fstT,subst_sndT,quo,rem,
    LeanProofs.ConciseIPRA.PTm.subst_zero,subst_ap2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_isEq,subst_inst2,subst_orbitIndex,subst_ap2]

private theorem mark_agrees (side : Bool) {y : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] lt a (total q p d f)) (hb : Γ ⊢[PRAAx] lt b (total q p d f))
    (hi : Γ ⊢[PRAAx] lt i (total q p d f))
    (eq : Γ ⊢[PRAAx] inst2 (factor side) (orbitIndex (args q p d f) i a b) (args q p d f) ≐ y) :
    let u := args q p d f
    Γ ⊢[PRAAx] isEq (inst2 (factor side) i u) zero ≐
      isEq (inst2 (factor side) (orbitIndex u zero a b) u) y := by
  intro u
  have row := factor_at (Γ := Γ) side q p d f i
  have off := factor_at (Γ := Γ) side q p d f (orbitIndex u zero a b)
  have val := (factor_at (Γ := Γ) side q p d f (orbitIndex u i a b)).eqSymm.eqTrans eq
  ipra_cases eq_or_ne (factorRank side q p d f i) zero as [hit,miss] with [hq,hp,ha,hb,hi,row,off,val]
  · have e := off.eqTrans ((factor_congr side hq hp ha hb hi hit).eqSymm.eqTrans val)
    exact (isEq_of_eq (row.eqTrans hit)).eqTrans (isEq_of_eq e).eqSymm
  refine (isEq_of_ne (.impI (miss.wk.impE (row.eqSymm.wk.eqTrans Prf.hyp0)))).eqTrans ?_
  apply Prf.eqSymm
  apply isEq_of_ne
  exact .impI (miss.wk.impE (factor_cancel side hq.wk hp.wk ha.wk hb.wk hi.wk
    (val.wk.eqTrans (Prf.hyp0.eqSymm.eqTrans off.wk))))

private theorem orbit_fibers (side : Bool) (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (src : Γ ⊢[PRAAx] fibers (factor side) col S (total q p d f) r (args q p d f) w) :
    let N := total q p d f
    let u := args q p d f
    Γ ⊢[PRAAx] fibers (indicator (factor side)) (mark side col) (orbit S N r u)
      N (r*N*N) (pairT u zero) (pairT N (pairT u w)) := by
  dsimp only [fibers,rowSupport]
  ipra_enter [hi,hj,miss] with [hq,hp,src] using [subst_total,subst_args,subst_fibers,
    subst_inst2,subst_rationalEq,subst_cell,subst_orbit,subst_scalarZero]
  ipra_scope [i,j] sh _ shifting [q,p,d,f]
  let N := total q' p' d' f'
  have pos := Common.pos_of_one_le (total_pos d' f' hq hp)
  have top := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) hj)
  have ht := Division.quo_lt_of_lt_mul pos (lt_congr (.eqRefl _) (mul_comm _ _) top)
  have ha := (div_mod_at (x := quo j N) pos).andE₂
  have hb := (div_mod_at (x := j) pos).andE₂
  have ia := range_at _ _ _ _ (permutes_ranks hq hp hi).andE₂.andE₁ ha
  have ib := range_at _ _ _ _ (permutes_ranks hq hp ia).andE₂.andE₁ hb
  refine rationalEq_trans (rationalEq_of_eq (orbit_at _ _ hi hj)) (fibers_at src ib ht ?_)
  exact .impI (miss.wk.impE ((indicator_at _ _ _ _).eqTrans
    ((mark_agrees side hq.wk hp.wk ha.wk hb.wk hi.wk Prf.hyp0).eqTrans
      (mark_at side col _ _ _ _).eqSymm)))

theorem ideal_complement_support (side : Bool)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (src : Γ ⊢[PRAAx] fibers (factor side) col S (total q p d f) r (args q p d f) w) :
    let N := total q p d f
    let u := args q p d f
    let C := complement (ideal S N r u) N
    Γ ⊢[PRAAx] supportedOn rowBody (factor side) N (pairT C zero) u zero :=
  complement_supported (orbit_fibers side hq hp src) (total_pos d f hq hp)
    ((factor_at _ _ _ _ _ _).eqTrans (factor_zero side d f hq hp))

#print axioms ideal_complement_support

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular
