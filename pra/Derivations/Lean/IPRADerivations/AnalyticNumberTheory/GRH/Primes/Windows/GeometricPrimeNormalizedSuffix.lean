import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.GeometricMomentBoundary
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderEntrySlope

/-! Factor the observed entry from every row of the original signed suffix.
The remaining geometric power depends on the offset, with the exact
shortened finite horizon used by the recurrence. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeometricPrimeNormalizedSuffix

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Independence (sum_scale)
open SignedGammaWindowSelection (Grid)
open SignedGammaWindowSelection.Grid (scalarAt)
open PrimeRemainderGeometricHinge (primeHinge crossing crossing_at crossing_le)
open GeometricMomentBoundary
  (Geometry exponentAt primeGeometry column pointwiseProduct indexPower weightBody prime_column_suffix)
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalHorner (qmul positive_product)
open RationalGaussianEmbedding (embed embed_congr embed_multiply)
open RationalNonnegativePowers (fraction_multiply fraction_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def offsetBody (g : Geometry) : PTm 2 :=
  let x := var 1
  let i := var 0
  let j := scalarAt g.start x
  let L := monus (scalarAt g.horizon x) j
  pw (j+i) (scalarAt g.order x)*pw (scalarAt g.numeratorBase x) i*
    pw (scalarAt g.denominatorBase x) (monus L i)

private theorem subst_scalarAt {m : ℕ} (σ : Fin n → PTm m) (p : PTm 1) (x : PTm n) :
    Syn.subst σ (scalarAt p x) = scalarAt p (Syn.subst σ x) := by
  simp only [scalarAt,Syn.subst_subst]

private theorem offset_at (g : Geometry) (i x : PTm n) :
    let j := scalarAt g.start x
    let L := monus (scalarAt g.horizon x) j
    inst2 (offsetBody g) i x =
      pw (j+i) (scalarAt g.order x)*pw (scalarAt g.numeratorBase x) i*
        pw (scalarAt g.denominatorBase x) (monus L i) := by
  simp only [offsetBody,inst2,subst_scalarAt,PTm.subst_mul,PTm.subst_add,PTm.subst_monus,
    subst_ap2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

def entryNumerator (g : Geometry) (x : PTm n) : PTm n :=
  scalarAt g.coefficient x*pw (scalarAt g.numeratorBase x) (scalarAt g.start x)

ipra_subst entryNumerator [subst_scalarAt]

private theorem take_offset (H j i : PTm n) (hj : Γ ⊢[PRAAx] le j H) :
    Γ ⊢[PRAAx] monus H (j+i) ≐ monus (monus H j) i := by
  let L := monus H j
  have split := (eq_add_of_le hj).eqTrans (add_comm j L)
  exact (congrMonus split (add_comm j i)).eqTrans (monus_add_add L i j)

private theorem signed_row_factor (g : Geometry) (i x : PTm n)
    (h : Γ ⊢[PRAAx] le (scalarAt g.start x) (scalarAt g.horizon x)) :
    Γ ⊢[PRAAx] inst2 (pointwiseProduct (indexPower g) (weightBody g)) i x ≐
      entryNumerator g x*inst2 (offsetBody g) i x := by
  let j := scalarAt g.start x
  let A := scalarAt g.denominatorBase x
  let B := scalarAt g.numeratorBase x
  let H := scalarAt g.horizon x
  let k := scalarAt g.order x
  let C := scalarAt g.coefficient x
  rw [offset_at]
  simp only [pointwiseProduct,indexPower,weightBody,exponentAt,inst2,subst_scalarAt,
    PTm.subst_mul,PTm.subst_add,PTm.subst_monus,subst_ap2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  change Γ ⊢[PRAAx] pw (j+i) k*(C*pw B (j+i)*pw A (monus H (j+i))) ≐
    (C*pw B j)*(pw (j+i) k*pw B i*pw A (monus (monus H j) i))
  exact (congrMul (.eqRefl _) (congrMul (congrMul (.eqRefl _) (pw_add B j i))
    (congrAp2 powF (take_offset H j i h) (.eqRefl _)))).eqTrans (by ipra_ring)

/-- The original weighted suffix folds are exactly the entry numeral
times the same geometric rate started at offset zero. -/
theorem suffix_integer_factor (positive : Bool) (grid : Grid) (horizon p : PTm 1) (x : PTm n) :
    let h := primeHinge grid horizon p
    let j := crossing h x
    let L := monus (scalarAt horizon x) j
    let g := primeGeometry positive grid horizon p
    Γ ⊢[PRAAx] ap2 (sumF (offB (column positive grid horizon p))) L (pairT j x) ≐
      entryNumerator g x*ap2 (sumF (offsetBody g)) L x := by
  intro h j L g
  refine (prime_column_suffix positive grid horizon p x).eqTrans ?_
  apply sum_scale
  refine .allI (.impI ?_)
  let y := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (Syn.shift L) :: Γ.map Fm.shift
  have le' : Δ ⊢[PRAAx] le (scalarAt g.start y) (scalarAt g.horizon y) := by
    rw [show scalarAt g.start y = crossing h y by simp only [g,primeGeometry,crossing_at,h]]
    exact crossing_le h y
  simpa only [Δ,i,y,g,Syn.shift,subst_entryNumerator] using signed_row_factor g i y le'

def entryDenominator (g : Geometry) (x : PTm n) : PTm n :=
  num 9*pw (scalarAt g.denominatorBase x) (scalarAt g.start x)

/-- Exact normalized suffix factorization for either sign and every
numerical moment. The factor at the occupied entry and the tail at
offset zero use the same total denominator as the original column. -/
theorem normalized_signed_suffix (positive : Bool) (grid : Grid) (horizon p : PTm 1) (x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x)) :
    let h := primeHinge grid horizon p
    let j := crossing h x
    let H := scalarAt horizon x
    let L := monus H j
    let g := primeGeometry positive grid horizon p
    let A := scalarAt g.denominatorBase x
    let V := ap2 (sumF (offB (column positive grid horizon p))) L (pairT j x)
    let W := ap2 (sumF (offsetBody g)) L x
    Γ ⊢[PRAAx] embed (fraction V (num 9*pw A H)) ≐
      qmul (embed (fraction (entryNumerator g x) (entryDenominator g x))) (embed (fraction W (pw A L))) := by
  intro h j H L g A V W
  have den : A = succ (scalarAt grid.denominator x)*pw (succ (scalarAt grid.denominator x))
    (pw (scalarAt grid.scale x) (num 3)) := by
    simp only [A,g,primeGeometry,primeHinge,scalarAt,PTm.subst_mul,subst_ap2,PTm.subst_num,
      ConciseIPRA.PTm.subst_succ]
  have hs := le_trans hS (le_succ_self _)
  have hA : Γ ⊢[PRAAx] le one A := den ▸ positive_product _ _ hs (pw_one_le hs _)
  have hL := pw_one_le hA L
  have hJ : Γ ⊢[PRAAx] le one (entryDenominator g x) :=
    positive_product (num 9) _ (Common.one_le_succ (num 8)) (pw_one_le hA _)
  have split : Γ ⊢[PRAAx] j+L ≐ H := (eq_add_of_le (crossing_le h x)).eqSymm
  have d : Γ ⊢[PRAAx] entryDenominator g x*pw A L ≐ num 9*pw A H := by
    have atStart : scalarAt g.start x = j := by simp only [g,j,h,primeGeometry,crossing_at]
    unfold entryDenominator
    rw [atStart]
    exact (by ipra_ring : Γ ⊢[PRAAx] num 9*pw A j*pw A L ≐ num 9*(pw A j*pw A L)).eqTrans
      (congrMul (.eqRefl _) ((pw_add A j L).eqSymm.eqTrans (congrAp2 powF split (.eqRefl _))))
  have num : Γ ⊢[PRAAx] V ≐ entryNumerator g x*W := suffix_integer_factor positive grid horizon p x
  exact (embed_congr (fraction_congr num d.eqSymm)).eqTrans
    ((embed_congr (fraction_multiply _ _ _ _ hJ hL).eqSymm).eqTrans (embed_multiply _ _))

open PrimeRemainderEntryCoefficient (normalizedWeight)
open PrimeRemainderNegativeEntry (negativeWeight)

def entryWeight (g : Geometry) (x : PTm n) : PTm n :=
  embed (fraction (entryNumerator g x) (entryDenominator g x))

private theorem embedded_fraction_equal (a b c d : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d) (e : Γ ⊢[PRAAx] a*d ≐ c*b) :
    Γ ⊢[PRAAx] embed (fraction a b) ≐ embed (fraction c d) :=
  (GaussianStirlingOddCoefficients.fraction_embed a b hb).eqTrans
    ((GaussianStirlingOddCoefficients.fraction_equal a b c d hb hd e).eqTrans
      (GaussianStirlingOddCoefficients.fraction_embed c d hd).eqSymm)

/-- The first factor of the entire positive suffix is exactly the
normalized representative already used by the observation fold. -/
theorem positive_entry_weight (grid : Grid) (horizon p : PTm 1) (x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x)) :
    let j := crossing (primeHinge grid horizon p) x
    let S := scalarAt grid.denominator x
    Γ ⊢[PRAAx] entryWeight (primeGeometry true grid horizon p) x ≐ normalizedWeight j S := by
  intro j S
  let e := pw (scalarAt grid.scale x) (num 3)
  let U := pw (succ S) e
  let A := succ S*U
  let B := S*U
  let ht := le_trans hS (le_succ_self (Γ := Γ) S)
  have hA := positive_product _ _ ht (pw_one_le ht e)
  have den := positive_product (num 9) _ (Common.one_le_succ (num 8)) (pw_one_le hA j)
  have rhs : Γ ⊢[PRAAx] le one (pw (succ S) j) := pw_one_le ht j
  have hh : Γ ⊢[PRAAx] embed (fraction (num 9*pw B j) (num 9*pw A j)) ≐ normalizedWeight j S := by
    unfold normalizedWeight
    refine embedded_fraction_equal _ _ _ _ den rhs ?_
    exact (congrMul (congrMul (.eqRefl _) (pw_mul_bases S U j)) (.eqRefl _)).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] (num 9*(pw S j*pw U j))*pw (succ S) j ≐
          pw S j*(num 9*(pw (succ S) j*pw U j))).eqTrans
        (congrMul (.eqRefl _) (congrMul (.eqRefl _) (pw_mul_bases (succ S) U j).eqSymm)))
  simp only [entryWeight,entryNumerator,entryDenominator,primeGeometry,if_true,crossing_at]
  simpa only [B,A,U,e,S,j,primeHinge,scalarAt,PTm.subst_mul,subst_ap2,PTm.subst_num,
    ConciseIPRA.PTm.subst_succ] using hh

/-- The first factor of the entire negative suffix is exactly the
normalized representative whose crossing discrepancy has already been paid. -/
theorem negative_entry_weight (grid : Grid) (horizon p : PTm 1) (x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x)) :
    let j := crossing (primeHinge grid horizon p) x
    let S := scalarAt grid.denominator x
    let e := pw (scalarAt grid.scale x) (num 3)
    Γ ⊢[PRAAx] entryWeight (primeGeometry false grid horizon p) x ≐ negativeWeight j S e (scalarAt p x) := by
  intro j S e
  let A := succ S*pw (succ S) e
  let B := S*pw S e
  let t := scalarAt p x
  let hs := le_trans hS (le_succ_self (Γ := Γ) S)
  have hA := positive_product _ _ hs (pw_one_le hs e)
  have hD := pw_one_le hA j
  have denom := positive_product (num 9) _ (Common.one_le_succ (num 8)) hD
  have hh : Γ ⊢[PRAAx] embed (fraction ((num 9*t)*pw B j) (num 9*pw A j)) ≐ negativeWeight j S e t := by
    unfold negativeWeight
    exact embedded_fraction_equal _ _ _ _ denom hD (by ipra_ring)
  simp only [entryWeight,entryNumerator,entryDenominator,primeGeometry,Bool.false_eq_true,if_false,crossing_at]
  simpa only [B,A,e,S,j,t,primeHinge,scalarAt,PTm.subst_mul,subst_ap2,PTm.subst_num,
    ConciseIPRA.PTm.subst_succ] using hh

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeometricPrimeNormalizedSuffix
