import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.GeometricPrimeWeightedRecurrence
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

private theorem factored_numerator (g : Geometry) (i k x : PTm n)
    (h : Γ ⊢[PRAAx] le (scalarAt g.start x) (scalarAt g.horizon x)) :
    let j := scalarAt g.start x
    let A := scalarAt g.denominatorBase x
    let B := scalarAt g.numeratorBase x
    let H := scalarAt g.horizon x
    let C := scalarAt g.coefficient x
    Γ ⊢[PRAAx] pw (j+i) k*(C*pw B (j+i)*pw A (monus H (j+i))) ≐
      entryNumerator g x*(pw (j+i) k*pw B i*pw A (monus (monus H j) i)) := by
  intro j A B H C
  exact (congrMul (.eqRefl _) (congrMul (congrMul (.eqRefl _) (pw_add B j i))
    (congrAp2 powF (take_offset H j i h) (.eqRefl _)))).eqTrans
      (by unfold entryNumerator; ipra_ring)

private theorem signed_row_factor (g : Geometry) (i x : PTm n)
    (h : Γ ⊢[PRAAx] le (scalarAt g.start x) (scalarAt g.horizon x)) :
    Γ ⊢[PRAAx] inst2 (pointwiseProduct (indexPower g) (weightBody g)) i x ≐
      entryNumerator g x*inst2 (offsetBody g) i x := by
  rw [offset_at]
  simp only [pointwiseProduct,indexPower,weightBody,exponentAt,inst2,subst_scalarAt,
    PTm.subst_mul,PTm.subst_add,PTm.subst_monus,subst_ap2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact factored_numerator g i (scalarAt g.order x) x h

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

open GeometricMomentRecurrence (powerBody momentAt lowerPowerMatrix column_moment)
open LeanProofs.IPRA.Combinatorics.Binomial (binom)

private def offsetMomentBody (g : Geometry) : PTm 2 :=
  let i := var 0
  let z := var 1
  let x := sndT z
  let j := scalarAt g.start x
  let L := monus (scalarAt g.horizon x) j
  pw (j+i) (fstT z)*pw (scalarAt g.numeratorBase x) i*
    pw (scalarAt g.denominatorBase x) (monus L i)

def offsetMoment (g : Geometry) (m k x : PTm n) : PTm n :=
  ap2 (sumF (offsetMomentBody g)) m (pairT k x)

private theorem moment_integer_factor (g : Geometry) (m k x : PTm n)
    (h : Γ ⊢[PRAAx] le (scalarAt g.start x) (scalarAt g.horizon x)) :
    Γ ⊢[PRAAx] momentAt g m k x ≐ entryNumerator g x*offsetMoment g m k x := by
  apply sum_scale
  refine .allI (.impI ?_)
  let X := Syn.shift x
  let r := Syn.shift k
  let y := pairT r X
  let i : PTm (n+1) := var 0
  let Δ := lt i (Syn.shift m)::Γ.map Fm.shift
  have hyd : Syn.shift (pairT k x) = y := by simp only [y,r,X,Syn.shift,subst_pairT]
  rw [hyd]
  have hh : Δ ⊢[PRAAx] le (scalarAt g.start X) (scalarAt g.horizon X) := by
    simpa only [Δ,X,Syn.shift,Fm.shift,subst_le,subst_scalarAt] using h.shift.wk
  let z := sndT y
  have start : Δ ⊢[PRAAx] scalarAt g.start X ≐ scalarAt g.start z :=
    Prf.eqCongr g.start (fun _ => (snd_pair r X).eqSymm)
  have finish : Δ ⊢[PRAAx] scalarAt g.horizon X ≐ scalarAt g.horizon z :=
    Prf.eqCongr g.horizon (fun _ => (snd_pair r X).eqSymm)
  have hz := le_congr start finish hh
  have hc : Δ ⊢[PRAAx] entryNumerator g z ≐ Syn.shift (entryNumerator g x) := by
    simpa only [Syn.shift,subst_entryNumerator,X,z] using
      (by ipra_congr (entryNumerator g (var 0) : PTm 1) with [snd_pair r X]
        using [subst_entryNumerator] :
        Δ ⊢[PRAAx] entryNumerator g (sndT y) ≐ entryNumerator g X)
  change Δ ⊢[PRAAx] inst2 (powerBody g) i y ≐ Syn.shift (entryNumerator g x)*inst2 (offsetMomentBody g) i y
  simp only [powerBody,offsetMomentBody,exponentAt,weightBody,inst2,subst_scalarAt,
    PTm.subst_mul,PTm.subst_add,PTm.subst_monus,subst_ap2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact (factored_numerator g i (fstT y) z hz).eqTrans (congrMul hc (.eqRefl _))

/-- Every actual lower-order moment from the recurrence has the same
normalized entry numerator, independently of its numerical order. -/
theorem normalized_lower_moment (g : Geometry) (m k x : PTm n)
    (h : Γ ⊢[PRAAx] le (scalarAt g.start x) (scalarAt g.horizon x))
    (hA : Γ ⊢[PRAAx] le one (scalarAt g.denominatorBase x)) :
    let A := scalarAt g.denominatorBase x
    let H := scalarAt g.horizon x
    let j := scalarAt g.start x
    let L := monus H j
    Γ ⊢[PRAAx] embed (fraction (momentAt g m k x) (num 9*pw A H)) ≐
      qmul (entryWeight g x) (embed (fraction (offsetMoment g m k x) (pw A L))) := by
  intro A H j L
  have hL := pw_one_le hA L
  have hJ : Γ ⊢[PRAAx] le one (entryDenominator g x) :=
    positive_product (num 9) _ (Common.one_le_succ (num 8)) (pw_one_le hA _)
  have split : Γ ⊢[PRAAx] j+L ≐ H := (eq_add_of_le h).eqSymm
  have d : Γ ⊢[PRAAx] entryDenominator g x*pw A L ≐ num 9*pw A H :=
    (by unfold entryDenominator; ipra_ring :
      Γ ⊢[PRAAx] entryDenominator g x*pw A L ≐ num 9*(pw A j*pw A L)).eqTrans
        (congrMul (.eqRefl _) ((pw_add A j L).eqSymm.eqTrans (congrAp2 powF split (.eqRefl _))))
  exact (embed_congr (fraction_congr (moment_integer_factor g m k x h) d.eqSymm)).eqTrans
    ((embed_congr (fraction_multiply _ _ _ _ hJ hL).eqSymm).eqTrans (embed_multiply _ _))

/-- The original lower-power matrix also preserves the entry factor
after taking its numerical moment column. -/
theorem lower_column_factor (g : Geometry) (m k x : PTm n)
    (h : Γ ⊢[PRAAx] le (scalarAt g.start x) (scalarAt g.horizon x)) :
    Γ ⊢[PRAAx] inst2 (pB (lowerPowerMatrix g)) k (pairT m x) ≐
      entryNumerator g x*(binom (scalarAt g.order x) k*offsetMoment g m k x) :=
  (column_moment g k m x).eqTrans
    ((congrMul (.eqRefl _) (moment_integer_factor g m k x h)).eqTrans (by ipra_ring))

open GeometricPrimeWeightedRecurrence (chargeAt)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrBinom)

ipra_subst offsetMoment [subst_ap2,subst_pairT]

def lowerOffsetBody (g : Geometry) : PTm 2 :=
  let z := var 1
  let r := var 0
  let x := sndT z
  binom (scalarAt g.order x) r*offsetMoment g (fstT z) r x

private theorem lower_offset_at (g : Geometry) (r L x : PTm n) :
    Γ ⊢[PRAAx] inst2 (lowerOffsetBody g) r (pairT L x) ≐
      binom (scalarAt g.order x) r*offsetMoment g L r x := by
  simp only [lowerOffsetBody,inst2,PTm.subst_mul,subst_offsetMoment,binom,LeanProofs.IPRA.Combinatorics.Binomial.bden,Products.fact,quo,subst_ap2,PTm.subst_monus,PTm.subst_zero,subst_scalarAt,
    subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  apply congrMul (congrBinom (Prf.eqCongr g.order (fun _ => snd_pair L x)) (.eqRefl r))
  ipra_congr (offsetMoment g (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair L x,.eqRefl r,snd_pair L x] using [subst_offsetMoment]

/-- The common entry contributes to the original lower-order sum exactly
once. Its remaining terms are the offset moments at the same finite horizon. -/
theorem lower_sum_factor (g : Geometry) (L x : PTm n)
    (h : Γ ⊢[PRAAx] le (scalarAt g.start x) (scalarAt g.horizon x)) :
    let k := scalarAt g.order x
    Γ ⊢[PRAAx] ap2 (sumF (pB (lowerPowerMatrix g))) k (pairT L x) ≐
      entryNumerator g x*ap2 (sumF (lowerOffsetBody g)) k (pairT L x) := by
  intro k
  apply sum_scale
  refine .allI (.impI ?_)
  let i : PTm (n+1) := var 0
  let X := Syn.shift x
  let M := Syn.shift L
  let Δ := lt i (Syn.shift k)::Γ.map Fm.shift
  have h' : Δ ⊢[PRAAx] le (scalarAt g.start X) (scalarAt g.horizon X) := by
    simpa only [Δ,X,Syn.shift,Fm.shift,subst_le,subst_scalarAt] using h.shift.wk
  have eq := (lower_column_factor g M i X h').eqTrans
    (congrMul (.eqRefl _) (lower_offset_at g i M X).eqSymm)
  simpa only [Δ,i,M,X,Syn.shift,subst_pairT,subst_entryNumerator] using eq

/-- The residual recurrence charge after taking out the literal entry. -/
def offsetCharge (g : Geometry) (A L x : PTm n) : PTm n :=
  scalarAt g.numeratorBase x*ap2 (sumF (lowerOffsetBody g)) (scalarAt g.order x) (pairT L x)+
    A*inst2 (offsetBody g) zero x

/-- Factor the actual charge used by the weighted centered recurrence,
including both its first-row and lower-order pieces. -/
theorem original_charge_factor (positive : Bool) (grid : Grid) (horizon p : PTm 1) (x : PTm n) :
    let h := primeHinge grid horizon p
    let L := monus (scalarAt horizon x) (crossing h x)
    let g := primeGeometry positive grid horizon p
    let A := succ (scalarAt grid.denominator x)*scalarAt h.largeBase x
    Γ ⊢[PRAAx] chargeAt positive grid horizon p x ≐ entryNumerator g x*offsetCharge g A L x := by
  intro h L g A
  have active : Γ ⊢[PRAAx] le (scalarAt g.start x) (scalarAt g.horizon x) := by
    rw [show scalarAt g.start x = crossing h x by simp only [g,primeGeometry,crossing_at,h]]
    exact crossing_le h x
  let P := entryNumerator g x
  let B := scalarAt g.numeratorBase x
  let T := ap2 (sumF (lowerOffsetBody g)) (scalarAt g.order x) (pairT L x)
  let W := inst2 (offsetBody g) zero x
  change Γ ⊢[PRAAx]
    B*ap2 (sumF (pB (lowerPowerMatrix g))) (scalarAt g.order x) (pairT L x)+
      A*inst2 (pointwiseProduct (indexPower g) (weightBody g)) zero x ≐ P*(B*T+A*W)
  exact (congrAdd (congrMul (.eqRefl _) (lower_sum_factor g L x active))
    (congrMul (.eqRefl _) (signed_row_factor g zero x active))).eqTrans (by ipra_ring)

/-- The actual recurrence charge in rational form uses the same entry
factor as the geometric and sampled observations. -/
theorem normalized_original_charge (positive : Bool) (grid : Grid) (horizon p : PTm 1) (x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt grid.denominator x)) :
    let h := primeHinge grid horizon p
    let H := scalarAt horizon x
    let j := crossing h x
    let L := monus H j
    let g := primeGeometry positive grid horizon p
    let A := succ (scalarAt grid.denominator x)*scalarAt h.largeBase x
    Γ ⊢[PRAAx] embed (fraction (chargeAt positive grid horizon p x) (num 9*pw A H)) ≐
      qmul (entryWeight g x) (embed (fraction (offsetCharge g A L x) (pw A L))) := by
  intro h H j L g A
  have aRead : A = succ (scalarAt grid.denominator x)*pw (succ (scalarAt grid.denominator x))
    (pw (scalarAt grid.scale x) (num 3)) := by
    simp only [A,h,primeHinge,scalarAt,subst_ap2,PTm.subst_num,ConciseIPRA.PTm.subst_succ]
  have hs := le_trans hS (le_succ_self _)
  have hA : Γ ⊢[PRAAx] le one A := aRead ▸ positive_product _ _ hs (pw_one_le hs _)
  have hL := pw_one_le hA L
  have atStart : scalarAt g.start x = j := by simp only [g,j,h,primeGeometry,crossing_at]
  have atA : scalarAt g.denominatorBase x = A := by
    simp only [g,A,h,primeGeometry,scalarAt,PTm.subst_mul,ConciseIPRA.PTm.subst_succ]
  have hJ : Γ ⊢[PRAAx] le one (entryDenominator g x) := by
    simp only [entryDenominator,atA,atStart]
    exact positive_product (num 9) _ (Common.one_le_succ (num 8)) (pw_one_le hA j)
  have split : Γ ⊢[PRAAx] j+L ≐ H := (eq_add_of_le (crossing_le h x)).eqSymm
  have d : Γ ⊢[PRAAx] entryDenominator g x*pw A L ≐ num 9*pw A H := by
    simp only [entryDenominator,atA,atStart]
    exact (by ipra_ring : Γ ⊢[PRAAx] num 9*pw A j*pw A L ≐ num 9*(pw A j*pw A L)).eqTrans
      (congrMul (.eqRefl _) ((pw_add A j L).eqSymm.eqTrans (congrAp2 powF split (.eqRefl _))))
  exact (embed_congr (fraction_congr (original_charge_factor positive grid horizon p x) d.eqSymm)).eqTrans
    ((embed_congr (fraction_multiply _ _ _ _ hJ hL).eqSymm).eqTrans (embed_multiply _ _))

open PrimeRemainderGeometricHinge (Hinge packedGrid packedPrimeHinge arithmeticCoefficient)
open PrimeRemainderHarmonicBound (SmoothingData)
open GeometricPrimeWeightedRecurrence (weightedChargeAt weightedChargeBody maskedChargeAt)

private theorem subst_crossing {m : ℕ} (σ : Fin n → PTm m) (h : Hinge) (x : PTm n) :
    Syn.subst σ (crossing h x) = crossing h (Syn.subst σ x) := by
  simp only [crossing,LeanProofs.IPRA.Search.mu,subst_ap2,subst_scalarAt]

ipra_subst offsetCharge [subst_scalarAt,subst_ap2,subst_pairT,subst_inst2,ConciseIPRA.PTm.subst_zero]

private theorem subst_chargeAt {m : ℕ} (σ : Fin n → PTm m) (positive : Bool) (grid : Grid)
    (horizon p : PTm 1) (x : PTm n) :
    Syn.subst σ (chargeAt positive grid horizon p x) =
      chargeAt positive grid horizon p (Syn.subst σ x) := by
  simp only [chargeAt,PTm.subst_add,PTm.subst_mul,PTm.subst_succ,PTm.subst_monus,PTm.subst_zero,
    subst_ap2,subst_pairT,subst_inst2,subst_scalarAt,subst_crossing]

def factoredWeightedChargeAt (positive : Bool) (grid : Grid) (horizon : PTm 1)
    (data : SmoothingData) (p x : PTm n) : PTm n :=
  let y := pairT p x
  let h := packedPrimeHinge grid horizon
  let H := scalarAt h.horizon y
  let j := crossing h y
  let L := monus H j
  let g := primeGeometry positive (packedGrid grid) h.horizon (fstT (var 0))
  let A := succ (scalarAt (packedGrid grid).denominator y)*scalarAt h.largeBase y
  let mask := monus one (eqb j H)
  inst2 (arithmeticCoefficient data) p x*(mask*(entryNumerator g y*offsetCharge g A L y))

def factoredWeightedChargeBody (positive : Bool) (grid : Grid) (horizon : PTm 1)
    (data : SmoothingData) : PTm 2 :=
  factoredWeightedChargeAt positive grid horizon data (var 0) (var 1)

private theorem factored_body_at (positive : Bool) (grid : Grid) (horizon : PTm 1)
    (data : SmoothingData) (p x : PTm n) :
    inst2 (factoredWeightedChargeBody positive grid horizon data) p x =
      factoredWeightedChargeAt positive grid horizon data p x := by
  change Syn.subst ![p,x] (factoredWeightedChargeAt positive grid horizon data (var 0) (var 1)) = _
  simp only [factoredWeightedChargeAt,PTm.subst_mul,PTm.subst_monus,one,PTm.subst_succ,PTm.subst_zero,
    subst_eqb,subst_pairT,subst_scalarAt,subst_crossing,subst_entryNumerator,subst_offsetCharge,subst_inst2,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem original_body_at (positive : Bool) (grid : Grid) (horizon : PTm 1)
    (data : SmoothingData) (p x : PTm n) :
    inst2 (weightedChargeBody positive grid horizon data) p x =
      weightedChargeAt positive grid horizon data p x := by
  change Syn.subst ![p,x] (weightedChargeAt positive grid horizon data (var 0) (var 1)) = _
  simp only [weightedChargeAt,maskedChargeAt,PTm.subst_mul,PTm.subst_monus,one,PTm.subst_succ,PTm.subst_zero,
    subst_chargeAt,subst_eqb,subst_crossing,subst_scalarAt,subst_pairT,subst_inst2,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private theorem factored_weighted_row (positive : Bool) (grid : Grid) (horizon : PTm 1)
    (data : SmoothingData) (p x : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedChargeBody positive grid horizon data) p x ≐
      inst2 (factoredWeightedChargeBody positive grid horizon data) p x := by
  rw [original_body_at,factored_body_at]
  exact congrMul (.eqRefl _) (congrMul (.eqRefl _)
    (original_charge_factor positive (packedGrid grid) (packedPrimeHinge grid horizon).horizon
      (fstT (var 0)) (pairT p x)))

/-- The literal weighted recurrence sum agrees with the masked fold of
the entry multiplier and its residual offset charge. -/
theorem weighted_charge_factor (positive : Bool) (grid : Grid) (horizon : PTm 1)
    (data : SmoothingData) (K x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (weightedChargeBody positive grid horizon data)) K x ≐
      ap2 (sumF (factoredWeightedChargeBody positive grid horizon data)) K x := by
  exact sum_congr_bounded _ _ x x K (.allI (.impI (factored_weighted_row positive grid horizon data
    (var 0) (Syn.shift x))))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeometricPrimeNormalizedSuffix
