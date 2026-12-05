import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedRealCharacterMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedRealCharacterSample

/-! The source of the finite real-character estimate is the same
rational sum of the signed rows that will compare to the raw evaluator. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedRealReciprocalPrefix

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open ComplexLogarithmRemainder (code oneCode zeroCode mul scale eval_re_code eval_im_code subst_code subst_oneCode)
open GaussianRootAlgebra (equal_of_values equal_refl re_add im_add re_scale im_scale
  re_one im_one re_zero im_zero re_sub im_sub re_mul im_mul)
open GaussianRationalMetric (qsub qsub_represents qsub_canonical)
open GaussianRationalHorner (ofGaussian subst_ofGaussian qmul qadd qzero
  canonical_unique ofGaussian_canonical ofGaussian_represents qadd_represents qmul_canonical
  represents_congr represents zero_represents qadd_canonical qmul_represents)
open GaussianRationalSyntheticDivision (qzero_canonical qmul_congr qsub_congr rescale_to)
open GaussianRationalFiniteSum (sum subst_sum termsEqual sum_congr_bounded)
open GaussianRationalLowerBounds (lower)
open StandardGaussianFiniteFolds (naturalPoint)
open GeneratedRealCharacterTable (digit positiveBody negativeBody positive_at negative_at)
open GeneratedRealCharacterSample (signedPoint subst_signedPoint)
open GeneratedRealCharacterMargin (exactNumerator exactValue exact_value_lower)
open GeneratedRealSignBits (positive negative)
open GeneratedRealCharacterDigits (squarePrincipal)
open GeneratedExponentTables (count)
open HarmonicLogSum (fact_quo)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def fraction (z : ZT n) (D : PTm n) : PTm n := ofGaussian (code z (ZT.ofNat zero)) D

ipra_subst fraction [ZT.subst,ZT.ofNat,subst_code,subst_ofGaussian]

private theorem subst_val {k : ℕ} (σ : Fin n → PTm k) (b : ZB) (i x : PTm n) :
    ZT.subst σ (b.val i x) = b.val (Syn.subst σ i) (Syn.subst σ x) := by
  simp only [ZT.subst,ZB.val,subst_inst2]

private def fractionBody (b : ZB) : PTm 2 :=
  fraction (b.val (var 0) (sndT (var 1))) (fstT (var 1))

private theorem fraction_body_at (b : ZB) (D x i : PTm n) :
    Γ ⊢[PRAAx] inst2 (fractionBody b) i (pairT D x) ≐ fraction (b.val i x) D := by
  simp only [fractionBody,inst2,subst_fraction,subst_val,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (fraction (b.val (var 0) (var 1)) (var 2) : PTm 3)
    with [.eqRefl i,snd_pair D x,fst_pair D x] using [subst_fraction,subst_val]

private theorem subst_signed_sum {k : ℕ} (σ : Fin n → PTm k) (b : ZB) (N x : PTm n) :
    ZT.subst σ (b.sum N x) = b.sum (Syn.subst σ N) (Syn.subst σ x) := by
  simp only [ZT.subst,ZB.sum,subst_ap2]

private def sumLaw (b : ZB) (N D x : PTm n) : Fm PTm n :=
  sum (fractionBody b) N (pairT D x) ≐ fraction (b.sum N x) D

ipra_subst sumLaw [subst_fraction,subst_signed_sum]

private theorem empty_fraction (b : ZB) (D x : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qzero ≐ fraction (b.sum zero x) D := by
  apply canonical_unique _ _ zeroCode D qzero_canonical (ofGaussian_canonical _ _ hD) hD
    (zero_represents D)
  refine represents_congr (.eqRefl _) ?_ (.eqRefl _) (ofGaussian_represents _ _ hD)
  apply equal_of_values
  · simp only [eval_re_code,ZB.toZ_sum_zero,re_zero]
  · simp only [eval_im_code,ZT.toZ_ofNat,Q.mk_zero,map_zero,im_zero]

private theorem fraction_sum_step (b : ZB) (N D x : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (ih : Γ ⊢[PRAAx] sumLaw b N D x) :
    Γ ⊢[PRAAx] sumLaw b (succ N) D x := by
  let a := code (b.sum N x) (ZT.ofNat zero)
  let v := code (b.val N x) (ZT.ofNat zero)
  let z := code (b.sum (succ N) x) (ZT.ofNat zero)
  have rep := qadd_represents (ofGaussian a D) (ofGaussian v D) a v D hD
    (ofGaussian_represents _ _ hD) (ofGaussian_represents _ _ hD)
  have join : Γ ⊢[PRAAx] qadd (ofGaussian a D) (ofGaussian v D) ≐ ofGaussian z D := by
    refine canonical_unique _ _ z D (qadd_canonical _ _) (ofGaussian_canonical _ _ hD) hD ?_
      (ofGaussian_represents _ _ hD)
    refine represents_congr (.eqRefl _) ?_ (.eqRefl _) rep
    apply equal_of_values
    · simp only [a,v,z,re_add,eval_re_code,ZB.toZ_sum_succ]
    · simp only [a,v,z,im_add,eval_im_code,ZT.toZ_ofNat,Q.mk_zero,map_zero]
      ring
  exact (GaussianRationalFiniteSum.sum_succ (fractionBody b) N (pairT D x)).eqTrans
    ((GaussianRationalSyntheticDivision.qadd_congr ih (fraction_body_at b D x N)).eqTrans join)

private theorem fraction_sum (b : ZB) (N D x : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] sumLaw b N D x := by
  have all : Γ ⊢[PRAAx] .all (sumLaw b (var 0) (Syn.shift D) (Syn.shift x)) := by
    ipra_qfind [subst_sumLaw]
    · exact (GaussianRationalFiniteSum.sum_zero (fractionBody b) (pairT D x)).eqTrans (empty_fraction b D x hD)
    · exact fraction_sum_step b (var 0) _ _ (Order.shift_one_le hD).wk Prf.hyp0
  simpa only [subst_sumLaw,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE N

def data (q o : PTm n) : PTm n := pairT q o
private def parameters (q o Y : PTm n) : PTm n := pairT Y (pairT q (data q o))
private def signedRow : ZB := reciprocalCharacter positiveBody negativeBody

/-- The standard real-character row with an exact reciprocal. -/
def reciprocalRow (q o i : PTm n) : PTm n :=
  qmul (signedPoint q o (rem (succ i) q)) (ofGaussian oneCode (succ i))

ipra_subst reciprocalRow [subst_signedPoint,subst_ofGaussian,subst_oneCode]

/-- This prefix has the signed original character as coefficient and the exact
rational reciprocal as weight. -/
def reciprocalBody : PTm 2 :=
  reciprocalRow (fstT (var 1)) (sndT (var 1)) (var 0)

theorem reciprocal_body_at (q o i : PTm n) :
    Γ ⊢[PRAAx] inst2 reciprocalBody i (data q o) ≐ reciprocalRow q o i := by
  simp only [reciprocalBody,data,inst2,subst_reciprocalRow,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (reciprocalRow (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair q o,snd_pair q o,.eqRefl i] using [subst_reciprocalRow]

local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

private theorem row_equal (q o Y i : PTm n) (hi : Γ ⊢[PRAAx] lt i Y) :
    Γ ⊢[PRAAx] reciprocalRow q o i ≐ fraction (signedRow.val i (parameters q o Y)) (fact Y) := by
  let N := succ i
  let F := fact Y
  let H := quo F N
  let r := rem N q
  let P := positive (digit q o r)
  let M := negative (digit q o r)
  let a := code (ZT.ofNat P) (ZT.ofNat zero)
  let b := code (ZT.ofNat M) (ZT.ofNat zero)
  let z := signedRow.val i (parameters q o Y)
  have hp : Γ ⊢[PRAAx] z.pos ≐ P*H :=
    (reciprocal_character_at positiveBody i Y (pairT q (data q o))).eqTrans
      (congrMul ((perB_at positiveBody N q (data q o)).eqTrans (positive_at q o r)) (.eqRefl H))
  have hm : Γ ⊢[PRAAx] z.neg ≐ M*H :=
    (reciprocal_character_at negativeBody i Y (pairT q (data q o))).eqTrans
      (congrMul ((perB_at negativeBody N q (data q o)).eqTrans (negative_at q o r)) (.eqRefl H))
  have hN : Γ ⊢[PRAAx] le one N := Common.one_le_succ i
  have hF : Γ ⊢[PRAAx] le one F := Common.one_le_of_pos (AnalyticNumberTheory.Primes.fact_pos Y)
  have ee : Γ ⊢[PRAAx] (one*N)*H ≐ F :=
    (congrMul (mul_comm one N |>.eqTrans (Common.mul_one_right N)) (.eqRefl H)).eqTrans (fact_quo hi).eqSymm
  have s : Γ ⊢[PRAAx] represents (signedPoint q o r) (GaussianRootAlgebra.sub a b) one :=
    qsub_represents _ _ _ _ _ (le_refl one)
      (ofGaussian_represents _ _ (le_refl one)) (ofGaussian_represents _ _ (le_refl one))
  have m := qmul_represents (signedPoint q o r) (ofGaussian oneCode N)
    (GaussianRootAlgebra.sub a b) oneCode one N (le_refl one) hN s (ofGaussian_represents _ _ hN)
  have rr := rescale_to _ _ _ H F m ee
  refine canonical_unique _ _ (code z (ZT.ofNat zero)) F
    (qmul_canonical _ _) (ofGaussian_canonical _ _ hF) hF ?_ (ofGaussian_represents _ _ hF)
  refine represents_congr (.eqRefl _) ?_ (.eqRefl _) rr
  apply equal_of_values
  · simp only [re_scale,re_mul,re_sub,re_one,im_one,a,b,eval_re_code,ZT.toZ_ofNat,toZ_def z,
      natEq hp,natEq hm,Q.mk_mul,map_mul]
    ring
  · simp only [im_scale,im_mul,im_sub,im_one,re_one,a,b,eval_im_code,ZT.toZ_ofNat,Q.mk_zero,map_zero]
    ring

/-- The factorial-cleared margin is exactly the margin for the literal sum
of separately represented rational reciprocals. -/
theorem prefix_eq (q o Y : PTm n) :
    Γ ⊢[PRAAx] sum reciprocalBody Y (data q o) ≐ exactValue q o Y := by
  have hF : Γ ⊢[PRAAx] le one (fact Y) := Common.one_le_of_pos (AnalyticNumberTheory.Primes.fact_pos Y)
  have hh : Γ ⊢[PRAAx] termsEqual reciprocalBody (fractionBody signedRow) Y
    (data q o) (pairT (fact Y) (parameters q o Y)) := by
    refine .allI (.impI ?_)
    simpa only [Syn.shift,data,parameters,fact,subst_ap2,ConciseIPRA.PTm.subst_zero,subst_pairT] using
      (reciprocal_body_at (Syn.shift q) (Syn.shift o) (var 0)).eqTrans
        ((row_equal (Syn.shift q) (Syn.shift o) (Syn.shift Y) (var 0) Prf.hyp0).eqTrans
          ((fraction_body_at signedRow (fact (Syn.shift Y))
            (parameters (Syn.shift q) (Syn.shift o) (Syn.shift Y)) (var 0)).eqSymm))
  exact (GaussianRationalFiniteSum.sum_congr_bounded _ _ Y _ _ hh).eqTrans
    (fraction_sum signedRow Y (fact Y) (parameters q o Y) hF)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedRealReciprocalPrefix
