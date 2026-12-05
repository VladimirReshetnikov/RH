import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.SignedGammaGeometricWeights
import IPRADerivations.Combinatorics.BinomialIdentities
import IPRADerivations.Core.CongruenceTactic

/-! Polynomial moments of the rational geometric grid. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaGeometricMoments

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_pos)
open LeanProofs.IPRA.Foundations.MixedRadix (pos_of_lt)
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_eq binom_zero' binom_self' pascal_at mul_cancel)
open SignedGammaGeometricWeights (weight geometricGrid total_mass centralScale geometric_moment_gap)
open SignedGammaWindowSelection (Grid)
open SignedGammaMomentBudget (componentMoment order tailMass)
open SignedGammaWindow (tailWeight)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private def rise (i k : PTm n) : PTm n := binom (i+k) k

ipra_subst rise [binom,quo,fact]

private theorem rise_advance (i k : PTm n) :
    Γ ⊢[PRAAx] fact (i+k) ≐ fact i*(fact k*rise i k) := by
  let e := congrAp2 factF (add_monus i k : Γ ⊢[PRAAx] monus (i+k) k ≐ i) (.eqRefl zero)
  have product : Γ ⊢[PRAAx] fact (i+k) ≐ (fact k*fact i)*rise i k :=
    (binom_eq (le_add_left k i)).eqTrans (congrMul (congrMul (.eqRefl _) e) (.eqRefl _))
  exact product.eqTrans (by ipra_ring)

private theorem factorial_rise_step (i k : PTm n) :
    Γ ⊢[PRAAx] fact (succ k)*rise i (succ k) ≐ (fact k*rise i k)*succ (i+k) := by
  have index : Γ ⊢[PRAAx] i+succ k ≐ succ (i+k) := by ipra_ring
  have e := (rise_advance i (succ k)).eqSymm.eqTrans (congrAp2 factF index (.eqRefl zero))
  have g := (fact_succ (Γ := Γ) (i+k) zero).eqTrans
    (congrMul (rise_advance i k) (.eqRefl _))
  exact mul_cancel (fact_pos i) ((e.eqTrans g).eqTrans (by ipra_ring))

private def powerRiseLaw (i k : PTm n) : Fm PTm n := le (pw i k) (fact k*rise i k)

ipra_subst powerRiseLaw [fact, subst_rise, subst_ap2]

private theorem power_le_rise_at (i k : PTm n) : Γ ⊢[PRAAx] powerRiseLaw i k := by
  have all : Γ ⊢[PRAAx] .all (powerRiseLaw (Syn.shift i) (var 0)) := by
    ipra_qfind (le_QF _ _) [subst_powerRiseLaw]
    · have base : Γ ⊢[PRAAx] fact zero*rise i zero ≐ one :=
        (congrMul (fact_zero (Γ := Γ) zero) (binom_zero' (i+zero))).eqTrans (one_mul _)
      exact le_congr (pw_zero i).eqSymm base.eqSymm (le_refl one)
    · let I := Syn.shift i
      let K : PTm (n+1) := var 0
      let Δ := powerRiseLaw I K :: Γ.map Fm.shift
      have h : Δ ⊢[PRAAx] le (pw I K) (fact K*rise I K) := Prf.hyp0
      have grow : Δ ⊢[PRAAx] le I (succ (I+K)) := le_trans (le_add_right I K) (le_succ_self (I+K))
      exact le_congr (pw_succ I K).eqSymm (factorial_rise_step I K).eqSymm (Common.mul_le_mul h grow)
  ipra_simpa_inst [subst_powerRiseLaw] using all.allE k

private theorem binom_top_congr {i j k : PTm n} (h : Γ ⊢[PRAAx] i ≐ j) :
    Γ ⊢[PRAAx] binom i k ≐ binom j k := by
  ipra_congr (binom (var 0) (var 1) : PTm 2) with [h,.eqRefl k] using [binom,quo,fact]

/-- The Pascal increment at the next positive index. -/
private theorem rise_pascal (i k : PTm n) :
    Γ ⊢[PRAAx] rise (succ i) (succ k) ≐ rise (succ i) k + rise i (succ k) := by
  let t := succ i+k
  have h : Γ ⊢[PRAAx] lt k t := le_congr (succ_eq_add_one k).eqSymm (by unfold t; ipra_ring)
    (add_le_add_left k (Common.one_le_succ i))
  have a : Γ ⊢[PRAAx] succ t ≐ succ i+succ k := by unfold t; ipra_ring
  have b : Γ ⊢[PRAAx] t ≐ i+succ k := by unfold t; ipra_ring
  unfold rise
  exact ((binom_top_congr a.eqSymm).eqTrans (pascal_at h)).eqTrans
    (congrAdd (.eqRefl _) (binom_top_congr b))

private theorem geometric_step (i S N : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] succ S*weight (succ i) S N ≐ S*weight i S N := by
  let d := monus N (succ i)
  have e : Γ ⊢[PRAAx] monus N i ≐ succ d :=
    (congrMonus ((eq_add_of_le hi).eqTrans (by unfold d; ipra_ring)) (.eqRefl _)).eqTrans (add_monus' _ _)
  have base := (congrAp2 powF e (.eqRefl (succ S))).eqTrans (pw_succ (succ S) d)
  unfold weight
  exact (congrMul (.eqRefl _) (congrMul (congrMul (.eqRefl _) (pw_succ S i)) (.eqRefl _))).eqTrans
    ((by ipra_ring : Γ ⊢[PRAAx] succ S*(num 9*(pw S i*S)*pw (succ S) d) ≐
      S*(num 9*pw S i*(pw (succ S) d*succ S))).eqTrans
    (congrMul (.eqRefl _) (congrMul (.eqRefl _) base.eqSymm)))

private def binomialRow (i k S N : PTm n) : PTm n := rise i k*weight i S N

ipra_subst binomialRow [subst_rise,weight,pw,subst_ap2]

private def momentArgs (k S N : PTm n) : PTm n := pairT k (pairT S N)

ipra_subst momentArgs [subst_pairT]

private def binomialBody : PTm 2 := binomialRow (var 0) (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

private theorem binomial_body_at (i k S N : PTm n) :
    Γ ⊢[PRAAx] inst2 binomialBody i (momentArgs k S N) ≐ binomialRow i k S N := by
  let x := momentArgs k S N
  have top : Γ ⊢[PRAAx] fstT x ≐ k := fst_pair _ _
  have tail : Γ ⊢[PRAAx] sndT x ≐ pairT S N := snd_pair _ _
  simp only [binomialBody,inst2,subst_binomialRow,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  change Γ ⊢[PRAAx] binomialRow i (fstT x) (fstT (sndT x)) (sndT (sndT x)) ≐ binomialRow i k S N
  ipra_congr (binomialRow (var 0) (var 1) (var 2) (var 3) : PTm 4) with
    [.eqRefl i,top,(congrFst tail).eqTrans (fst_pair _ _),(congrSnd tail).eqTrans (snd_pair _ _)]
    using [subst_binomialRow]

private theorem binomial_row_step (i k S N : PTm n) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] succ S*binomialRow (succ i) (succ k) S N ≐
      succ S*binomialRow (succ i) k S N+S*binomialRow i (succ k) S N := by
  let w := weight (succ i) S N
  let r := rise (succ i) k
  let v := rise i (succ k)
  have e : Γ ⊢[PRAAx] succ S*binomialRow (succ i) (succ k) S N ≐
      succ S*((r+v)*w) := congrMul (.eqRefl _) (congrMul (rise_pascal i k) (.eqRefl _))
  have closed : Γ ⊢[PRAAx] succ S*((r+v)*w) ≐ (succ S*(r*w)+v*(succ S*w)) := by ipra_ring
  exact e.eqTrans (closed.eqTrans ((congrAdd (.eqRefl _) (congrMul (.eqRefl _) (geometric_step i S N hi))).eqTrans
    (by unfold binomialRow r v w; ipra_ring)))

private def binomialMoment (k S N M : PTm n) : PTm n :=
  ap2 (sumF binomialBody) M (momentArgs k S N)

ipra_subst binomialMoment [subst_momentArgs,subst_ap2]

private theorem binomial_moment_step (k S N M : PTm n) (hM : Γ ⊢[PRAAx] le M N) :
    Γ ⊢[PRAAx] le (binomialMoment (succ k) S N (succ M)) (succ S*binomialMoment k S N (succ M)) := by
  let x := momentArgs (succ k) S N
  let y := momentArgs k S N
  let B (t : PTm n) := ap2 (sumF binomialBody) (succ M) t
  let P (t : PTm n) := ap2 (sumF (shiftBody binomialBody)) M t
  have hs : Syn.shift (succ S) = succ (Syn.shift S) := by simp [Syn.shift]
  have hx : Syn.shift x = momentArgs (succ (Syn.shift k)) (Syn.shift S) (Syn.shift N) := by
    simp only [x,Syn.shift,subst_momentArgs,ConciseIPRA.PTm.subst_succ]
  have hy : Syn.shift y = momentArgs (Syn.shift k) (Syn.shift S) (Syn.shift N) := by
    simp only [y,Syn.shift,subst_momentArgs]
  have shiftPay : Γ ⊢[PRAAx] le (succ S*P x) (succ S*P y+S*ap2 (sumF binomialBody) M x) := by
    refine sum_scaled_le_weighted_pair (shiftBody binomialBody) (shiftBody binomialBody) binomialBody
      (succ S) (succ S) S x y x M (.allI (.impI ?_))
    rw [hs,hx,hy,inst2_shiftBody,inst2_shiftBody]
    let Δ := lt (var 0) (Syn.shift M) :: Γ.map Fm.shift
    have index : Δ ⊢[PRAAx] lt (var 0) (Syn.shift N) := lt_of_lt_of_le Prf.hyp0 (Order.shift_le hM).wk
    have e := binomial_row_step (var 0) (Syn.shift k) (Syn.shift S) (Syn.shift N) index
    have a := binomial_body_at (Γ := Δ) (succ (var 0)) (succ (Syn.shift k)) (Syn.shift S) (Syn.shift N)
    have b := binomial_body_at (Γ := Δ) (succ (var 0)) (Syn.shift k) (Syn.shift S) (Syn.shift N)
    have c := binomial_body_at (Γ := Δ) (var 0) (succ (Syn.shift k)) (Syn.shift S) (Syn.shift N)
    exact le_congr (congrMul (.eqRefl _) a).eqSymm
      (congrAdd (congrMul (.eqRefl _) b) (congrMul (.eqRefl _) c)).eqSymm
      (le_congr e.eqSymm (.eqRefl _) (le_refl _))
  have head (j : PTm n) : Γ ⊢[PRAAx] inst2 binomialBody zero (momentArgs j S N) ≐ weight zero S N := by
    have base : Γ ⊢[PRAAx] rise zero j ≐ one := (binom_top_congr (zero_add j)).eqTrans (binom_self' j)
    exact (binomial_body_at zero j S N).eqTrans
      ((congrMul base (.eqRefl _)).eqTrans (one_mul _))
  have a : Γ ⊢[PRAAx] B x ≐ weight zero S N+P x :=
    (sum_shift binomialBody M x).eqTrans (congrAdd (head (succ k)) (.eqRefl _))
  have b : Γ ⊢[PRAAx] B y ≐ weight zero S N+P y :=
    (sum_shift binomialBody M y).eqTrans (congrAdd (head k) (.eqRefl _))
  have pref : Γ ⊢[PRAAx] le (ap2 (sumF binomialBody) M x) (B x) :=
    le_congr (.eqRefl _) (sum_succ' binomialBody M x).eqSymm (le_add_right _ _)
  have h : Γ ⊢[PRAAx] le (succ S*B x) (succ S*B y+S*B x) := by
    have total := add_le_add_left (succ S*weight zero S N)
      (le_trans shiftPay (add_le_add_left (succ S*P y) (mul_le_mul_left S pref)))
    exact le_congr (by ipra_lc -𝔞(succ S)*natEq a) (by ipra_lc -𝔞(succ S)*natEq b) total
  change Γ ⊢[PRAAx] le (B x) (succ S*B y)
  exact le_of_add_le_add_right (c := S*B x) (le_congr (by ipra_ring) (.eqRefl _) h)

private def momentLaw (k S N M : PTm n) : Fm PTm n :=
  le (binomialMoment k S N (succ M)) (pw (succ S) k*binomialMoment zero S N (succ M))

ipra_subst momentLaw [subst_binomialMoment]

private theorem binomial_moment_bound_succ (k S N M : PTm n) (hM : Γ ⊢[PRAAx] le M N) :
    Γ ⊢[PRAAx] momentLaw k S N M := by
  have all : Γ ⊢[PRAAx] .all (momentLaw (var 0) (Syn.shift S) (Syn.shift N) (Syn.shift M)) := by
    ipra_qfind (le_QF _ _) [subst_momentLaw]
    · exact le_congr (.eqRefl _) ((congrMul (pw_zero (succ S)) (.eqRefl _)).eqTrans (one_mul _)).eqSymm (le_refl _)
    · let s := Syn.shift S
      let t := Syn.shift N
      let m := Syn.shift M
      let j : PTm (n+1) := var 0
      let Δ := momentLaw j s t m :: Γ.map Fm.shift
      have previous : Δ ⊢[PRAAx] le (binomialMoment j s t (succ m))
          (pw (succ s) j*binomialMoment zero s t (succ m)) := Prf.hyp0
      have e := congrMul (pw_succ (Γ := Δ) (succ s) j) (.eqRefl (binomialMoment zero s t (succ m)))
      exact le_trans (binomial_moment_step j s t m (Order.shift_le hM).wk)
        (le_congr (.eqRefl _) ((by ipra_ring : Δ ⊢[PRAAx]
          succ s*(pw (succ s) j*binomialMoment zero s t (succ m)) ≐
          (pw (succ s) j*succ s)*binomialMoment zero s t (succ m)).eqTrans e.eqSymm)
          (mul_le_mul_left (succ s) previous))
  ipra_simpa_inst [subst_momentLaw] using all.allE k

private theorem binomial_moment_bound (k S N : PTm n) : Γ ⊢[PRAAx]
    le (binomialMoment k S N N) (pw (succ S) k*binomialMoment zero S N N) := by
  let M := pred N
  refine .orE (lt_or_le zero N) ?_ ?_
  · have e : (lt zero N :: Γ) ⊢[PRAAx] N ≐ succ M := pos_of_lt Prf.hyp0
    have m : (lt zero N :: Γ) ⊢[PRAAx] le M N := le_congr (.eqRefl _) e.eqSymm (le_succ_self M)
    have changeCount (j : PTm n) : (lt zero N :: Γ) ⊢[PRAAx] binomialMoment j S N (succ M) ≐ binomialMoment j S N N :=
      congrAp2 (sumF binomialBody) e.eqSymm (.eqRefl _)
    exact le_congr (changeCount k) (congrMul (.eqRefl _) (changeCount zero)) (binomial_moment_bound_succ k S N M m)
  · have e : (le N zero :: Γ) ⊢[PRAAx] N ≐ zero := le_antisymm Prf.hyp0 (zero_le _)
    have z : (le N zero :: Γ) ⊢[PRAAx] binomialMoment k S N N ≐ zero :=
      (congrAp2 (sumF binomialBody) e (.eqRefl _)).eqTrans (sum_zero _ _)
    exact le_congr z.eqSymm (.eqRefl _) (zero_le _)

private def monomialBody (grid : Grid) (d : PTm 1) : PTm 2 :=
  pw (var 0) (Grid.scalarAt d (var 1))*grid.weight

private def scaledBinomialBody : PTm 2 := fact (fstT (var 1))*binomialBody

private theorem geometric_weight_at (grid : Grid) (horizon : PTm 1) (i x : PTm n) :
    inst2 (geometricGrid grid horizon).weight i x =
      weight i (Grid.scalarAt grid.denominator x) (Grid.scalarAt horizon x) := by
  simp only [geometricGrid, weight, inst2, Grid.scalarAt, PTm.subst_mul, subst_ap2, PTm.subst_monus,
    PTm.subst_num, ConciseIPRA.PTm.subst_succ, Syn.subst_subst, Syn.subst_var, Matrix.cons_val_one,
    Matrix.cons_val_zero]

private theorem monomial_at (grid : Grid) (horizon d : PTm 1) (i x : PTm n) :
    inst2 (monomialBody (geometricGrid grid horizon) d) i x =
      pw i (Grid.scalarAt d x)*weight i (Grid.scalarAt grid.denominator x) (Grid.scalarAt horizon x) := by
  have e : inst2 (monomialBody (geometricGrid grid horizon) d) i x =
      pw i (Grid.scalarAt d x)*inst2 (geometricGrid grid horizon).weight i x := by
    simp only [monomialBody,inst2,PTm.subst_mul,subst_ap2,Grid.scalarAt,Syn.subst_subst,Syn.subst_var,
      Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [e,geometric_weight_at]

private theorem scaled_binomial_at (i k S N : PTm n) :
    Γ ⊢[PRAAx] inst2 scaledBinomialBody i (momentArgs k S N) ≐
      fact k*inst2 binomialBody i (momentArgs k S N) := by
  have top : Γ ⊢[PRAAx] fstT (momentArgs k S N) ≐ k := fst_pair _ _
  change Γ ⊢[PRAAx] inst2 scaledBinomialBody i (momentArgs k S N) ≐
    fact k*Syn.subst ![i,momentArgs k S N] binomialBody
  simp only [scaledBinomialBody,inst2,fact,PTm.subst_mul,subst_ap2,subst_fstT,Syn.subst_var,
    Matrix.cons_val_one,ConciseIPRA.PTm.subst_zero]
  exact congrMul (congrAp2 factF top (.eqRefl _)) (.eqRefl _)

private theorem scalar_shift (d : PTm 1) (x : PTm n) :
    Grid.scalarAt d (Syn.shift x) = Syn.shift (Grid.scalarAt d x) := by
  simp only [Grid.scalarAt,Syn.shift,Syn.subst_subst]

/-- The d-th ordinary moment is paid by `d!` times the d-th power of
`S+1`, relative to the grid's exact zeroth mass. -/
theorem geometric_monomial_bound (grid : Grid) (horizon d : PTm 1) (x : PTm n) :
    let S := Grid.scalarAt grid.denominator x
    let N := Grid.scalarAt horizon x
    let k := Grid.scalarAt d x
    let g := geometricGrid grid horizon
    Γ ⊢[PRAAx] le (ap2 (sumF (monomialBody g d)) N x)
      (fact k*pw (succ S) k*ap2 (sumF g.weight) N x) := by
  intro S N k g
  let z := momentArgs k S N
  let z₀ := momentArgs zero S N
  have hz : Syn.shift z = momentArgs (Syn.shift k) (Syn.shift S) (Syn.shift N) := by
    simp only [z,Syn.shift,subst_momentArgs]
  have hz₀ : Syn.shift z₀ = momentArgs zero (Syn.shift S) (Syn.shift N) := by
    simp only [z₀,Syn.shift,subst_momentArgs,ConciseIPRA.PTm.subst_zero]
  have added : Γ ⊢[PRAAx] le (ap2 (sumF (monomialBody g d)) N x)
      (ap2 (sumF scaledBinomialBody) N z) := by
    refine sum_le_params (monomialBody g d) scaledBinomialBody x z N (.allI (.impI ?_))
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let i : PTm (n+1) := var 0
    change Δ ⊢[PRAAx] le (inst2 (monomialBody (geometricGrid grid horizon) d) i (Syn.shift x))
      (inst2 scaledBinomialBody i (Syn.shift z))
    rw [monomial_at,hz,scalar_shift,scalar_shift,scalar_shift]
    have pay : Δ ⊢[PRAAx] powerRiseLaw i (Syn.shift k) := power_le_rise_at i (Syn.shift k)
    have row := mul_le_mul_right (weight i (Syn.shift S) (Syn.shift N)) pay
    have read := (scaled_binomial_at (Γ := Δ) i (Syn.shift k) (Syn.shift S) (Syn.shift N)).eqTrans
      (congrMul (.eqRefl _) (binomial_body_at i (Syn.shift k) (Syn.shift S) (Syn.shift N)))
    exact le_congr (.eqRefl _) ((by unfold binomialRow; ipra_ring : Δ ⊢[PRAAx]
      (fact (Syn.shift k)*rise i (Syn.shift k))*weight i (Syn.shift S) (Syn.shift N) ≐
      fact (Syn.shift k)*binomialRow i (Syn.shift k) (Syn.shift S) (Syn.shift N)).eqTrans read.eqSymm) row
  have factPay : Γ ⊢[PRAAx] ap2 (sumF scaledBinomialBody) N z ≐ fact k*binomialMoment k S N N := by
    refine sum_scale_bounded scaledBinomialBody binomialBody N _ z z (.allI (.impI ?_))
    rw [hz]
    simpa only [Syn.shift,fact,subst_ap2,ConciseIPRA.PTm.subst_zero] using
      (scaled_binomial_at (var 0) (Syn.shift k) (Syn.shift S) (Syn.shift N))
  have base : Γ ⊢[PRAAx] binomialMoment zero S N N ≐ ap2 (sumF g.weight) N x := by
    refine sum_congr_bounded binomialBody g.weight z₀ x N (.allI (.impI ?_))
    let i : PTm (n+1) := var 0
    change _ ⊢[PRAAx] inst2 binomialBody i (Syn.shift z₀) ≐
      inst2 (geometricGrid grid horizon).weight i (Syn.shift x)
    rw [hz₀,geometric_weight_at,scalar_shift,scalar_shift]
    exact (binomial_body_at i zero (Syn.shift S) (Syn.shift N)).eqTrans
      ((congrMul (binom_zero' (i+zero)) (.eqRefl _)).eqTrans (one_mul _))
  exact le_trans (le_congr (.eqRefl _) factPay added)
    (le_congr (.eqRefl _) ((congrMul (.eqRefl _) (congrMul (.eqRefl _) base)).eqTrans (by ipra_ring))
      (mul_le_mul_left (fact k) (binomial_moment_bound k S N)))

/-- Coefficient of the terminal row on the denominator `9(S+1)^N`. -/
def endpointNumerator (k S N : PTm n) : PTm n := pw N k*(num 9*pw S N)

/-- A terminal row above this explicit threshold weighs at most `1/P`.
The next numerical moment bounds the row with an extra factor of its
index, after appending the terminal row to the original prefix. -/
theorem endpoint_numerator_bound (grid : Grid) (endRow d : PTm 1) (x P : PTm n)
    (budget : Γ ⊢[PRAAx] le
      (P*(fact (succ (Grid.scalarAt d x))*pw (succ (Grid.scalarAt grid.denominator x))
        (succ (succ (Grid.scalarAt d x))))) (Grid.scalarAt endRow x)) :
    let N := Grid.scalarAt endRow x
    let k := Grid.scalarAt d x
    let S := Grid.scalarAt grid.denominator x
    Γ ⊢[PRAAx] le (P*endpointNumerator k S N) (num 9*pw (succ S) N) := by
  intro N k S
  let B := succ S
  let C := fact (succ k)*pw B (succ (succ k))
  let D := num 9*pw B N
  let V := endpointNumerator k S N
  let g := geometricGrid grid (succ endRow)
  have readN : Grid.scalarAt (succ endRow) x = succ N := by simp only [Grid.scalarAt,N,PTm.subst_succ]
  have readK : Grid.scalarAt (succ d) x = succ k := by simp only [Grid.scalarAt,k,PTm.subst_succ]
  have moment := geometric_monomial_bound (Γ := Γ) grid (succ endRow) (succ d) x
  have mass := total_mass (Γ := Γ) grid (succ endRow) x
  have hit : Γ ⊢[PRAAx] le (inst2 (monomialBody g (succ d)) N x)
      (ap2 (sumF (monomialBody g (succ d))) (succ N) x) := term_le_sum _ (le_refl _)
  have read : Γ ⊢[PRAAx] inst2 (monomialBody g (succ d)) N x ≐ B*(N*V) := by
    change Γ ⊢[PRAAx] inst2 (monomialBody (geometricGrid grid (succ endRow)) (succ d)) N x ≐ B*(N*V)
    rw [monomial_at,readN,readK]
    unfold weight V endpointNumerator
    have off : Γ ⊢[PRAAx] monus (succ N) N ≐ one :=
      Common.monus_of_eq (succ_eq_add_one N)
    exact (congrMul (pw_succ N k) (congrMul (.eqRefl _)
      ((congrAp2 powF off (.eqRefl _)).eqTrans (pw_one _)))).eqTrans
      (by dsimp only [B,S]; ipra_ring)
  have raw : Γ ⊢[PRAAx] le (N*V) (C*D) := by
    have moments : Γ ⊢[PRAAx] le (ap2 (sumF (monomialBody g (succ d))) (succ N) x)
        (fact (succ k)*pw B (succ k)*ap2 (sumF g.weight) (succ N) x) := by
      simpa only [readN,readK] using moment
    have total : Γ ⊢[PRAAx] le (ap2 (sumF g.weight) (succ N) x)
        (num 9*pw B (succ (succ N))) := by
      simpa only [readN] using mass
    have bound := le_trans (le_trans hit moments) (mul_le_mul_left (fact (succ k)*pw B (succ k)) total)
    have pn : Γ ⊢[PRAAx] pw B (succ (succ N)) ≐ (pw B N*B)*B :=
      (pw_succ B (succ N)).eqTrans (congrMul (pw_succ B N) (.eqRefl _))
    have rhs : Γ ⊢[PRAAx] fact (succ k)*pw B (succ k)*(num 9*pw B (succ (succ N))) ≐ B*(C*D) :=
      (congrMul (.eqRefl _) (congrMul (.eqRefl _) pn)).eqTrans
        ((by dsimp only [D]; ipra_ring : Γ ⊢[PRAAx]
          fact (succ k)*pw B (succ k)*(num 9*((pw B N*B)*B)) ≐
            B*((fact (succ k)*(pw B (succ k)*B))*D)).eqTrans
          (congrMul (.eqRefl _) (congrMul (congrMul (.eqRefl _) (pw_succ B (succ k)).eqSymm) (.eqRefl _))))
    exact Common.mul_cancel_le (Order.succ_le_succ (zero_le S)) (le_congr read rhs bound)
  have hFact : Γ ⊢[PRAAx] le one (fact (succ k)) :=
    le_congr (.eqRefl _) (fact_pos _).eqSymm (Order.succ_le_succ (zero_le _))
  have positive : Γ ⊢[PRAAx] le one C :=
    le_congr (one_mul one) (.eqRefl _) (Common.mul_le_mul hFact (pw_one_le (Order.succ_le_succ (zero_le S)) _))
  have scaled : Γ ⊢[PRAAx] le (P*C*V) (C*D) := le_trans (mul_le_mul_right V budget) raw
  change Γ ⊢[PRAAx] le (P*V) D
  exact Common.mul_cancel_le positive (le_congr (by ipra_ring) (.eqRefl _) scaled)

private def scaleBody (s : PTm 1) (f : PTm 2) : PTm 2 := Grid.scalarAt s (var 1)*f

private theorem sum_scaleBody (s : PTm 1) (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (scaleBody s f)) N x ≐ Grid.scalarAt s x*ap2 (sumF f) N x := by
  refine sum_scale_bounded (scaleBody s f) f N _ x x (.allI (.impI ?_))
  simp only [scaleBody, inst2, PTm.subst_mul, Grid.scalarAt, Syn.shift, Syn.subst_subst,
    Syn.subst_var, Matrix.cons_val_one]
  exact .eqRefl _

private theorem tail_expand (grid : Grid) (N x : PTm n) :
    let S := Grid.scalarAt grid.denominator x
    let d := grid.order+grid.order
    let j := Grid.scalarAt d x
    let m (p : PTm 1) := ap2 (sumF (monomialBody grid p)) N x
    Γ ⊢[PRAAx] tailMass grid N x ≐
      (pw S (succ j)*ap2 (sumF grid.weight) N x+pw S j*m one)+(S*m d+m (succ d)) := by
  intro S d j m
  let f₀ := scaleBody (pw grid.denominator (succ d)) grid.weight
  let f₁ := scaleBody (pw grid.denominator d) (monomialBody grid one)
  let f₂ := scaleBody grid.denominator (monomialBody grid d)
  let f₃ := monomialBody grid (succ d)
  let f := addBody (addBody f₀ f₁) (addBody f₂ f₃)
  have e : Γ ⊢[PRAAx] tailMass grid N x ≐ ap2 (sumF f) N x := by
    refine sum_congr_bounded _ f x x N (.allI (.impI ?_))
    let i : PTm (n+1) := var 0
    let y := Syn.shift x
    let A := Grid.scalarAt grid.denominator y
    let D := Grid.scalarAt grid.order y+Grid.scalarAt grid.order y
    let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
    let w := inst2 grid.weight i y
    change _ ⊢[PRAAx] inst2 (tailWeight (var 0) (Grid.scalarAt grid.denominator (var 1))
      (Grid.scalarAt grid.order (var 1)) grid.weight) i y ≐ inst2 f i y
    simp only [tailWeight,f,f₀,f₁,f₂,f₃,scaleBody,monomialBody,addBody,inst2,Grid.scalarAt,
      PTm.subst_mul,PTm.subst_add,subst_ap2,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,
      Syn.subst_subst,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero,one,d]
    change Δ ⊢[PRAAx] (A+i)*(pw A D+pw i D)*w ≐
      pw A (succ D)*w+pw A D*(pw i one*w)+(A*(pw i D*w)+pw i (succ D)*w)
    have eA := natEq (pw_succ (Γ := Δ) A D)
    have ei := natEq (pw_one (Γ := Δ) i)
    have eD := natEq (pw_succ (Γ := Δ) i D)
    apply deriveNat
    ipra_simps
    rw [eA,ei,eD]
    ring
  have sums : Γ ⊢[PRAAx] ap2 (sumF f) N x ≐
      (ap2 (sumF f₀) N x+ap2 (sumF f₁) N x)+(ap2 (sumF f₂) N x+ap2 (sumF f₃) N x) :=
    (sum_add (addBody f₀ f₁) (addBody f₂ f₃) N x).eqTrans
      (congrAdd (sum_add f₀ f₁ N x) (sum_add f₂ f₃ N x))
  have a := sum_scaleBody (Γ := Γ) (pw grid.denominator (succ d)) grid.weight N x
  have b := sum_scaleBody (Γ := Γ) (pw grid.denominator d) (monomialBody grid one) N x
  have c := sum_scaleBody (Γ := Γ) grid.denominator (monomialBody grid d) N x
  exact e.eqTrans (sums.eqTrans (by
    simpa only [Grid.scalarAt,subst_ap2,ConciseIPRA.PTm.subst_succ,f₀,f₁,f₂,f₃,m,j,S] using
      congrAdd (congrAdd a b) (congrAdd c (.eqRefl _))))

/-- An explicit coefficient for the four polynomial terms of the tail. -/
def tailCoefficient (k : PTm n) : PTm n :=
  one+fact one*pw two one+fact (k+k)*pw two (k+k)+fact (succ (k+k))*pw two (succ (k+k))

/-- The actual geometric grid's tail mass is bounded uniformly in its
horizon. The extra factor of `S` clears the tail's linear factor. -/
theorem geometric_tail_mass_bound (grid : Grid) (horizon : PTm 1) (x : PTm n)
    (hS : Γ ⊢[PRAAx] le one (Grid.scalarAt grid.denominator x)) :
    let S := Grid.scalarAt grid.denominator x
    let N := Grid.scalarAt horizon x
    let k := Grid.scalarAt grid.order x
    Γ ⊢[PRAAx] le (tailMass (geometricGrid grid horizon) N x)
      (tailCoefficient k*(pw S (succ (k+k))*(num 18*S*pw (succ S) N))) := by
  intro S N k
  let g := geometricGrid grid horizon
  let W := pw (succ S) N
  let Z := num 18*S*W
  let d := grid.order+grid.order
  let j := k+k
  let P := pw S j
  let L := pw S (succ j)
  let m (p : PTm 1) := ap2 (sumF (monomialBody g p)) N x
  have hd : Grid.scalarAt d x = j := by simp only [d,j,k,Grid.scalarAt,PTm.subst_add]
  have hd' : Grid.scalarAt (succ d) x = succ j := by
    change succ (Grid.scalarAt d x) = succ j
    rw [hd]
  have h1 : Grid.scalarAt one x = one := by simp [Grid.scalarAt,one]
  have s₂ : Γ ⊢[PRAAx] le (succ S) (two*S) :=
    le_congr (succ_eq_add_one S).eqSymm (by ipra_ring) (add_le_add_left S hS)
  have mass : Γ ⊢[PRAAx] le (ap2 (sumF g.weight) N x) Z := by
    have grow := mul_le_mul_left (num 9*W) s₂
    have left : Γ ⊢[PRAAx] num 9*W*succ S ≐ num 9*pw (succ S) (succ N) :=
      (by ipra_ring : Γ ⊢[PRAAx] num 9*W*succ S ≐ num 9*(W*succ S)).eqTrans
      (congrMul (.eqRefl _) (pw_succ (succ S) N).eqSymm)
    exact le_trans (total_mass grid horizon x) (le_congr left (by unfold Z; ipra_ring) grow)
  have cap (p : PTm 1) : let e := Grid.scalarAt p x
      Γ ⊢[PRAAx] le (m p) ((fact e*pw two e)*(pw S e*Z)) := by
    intro e
    have expand : Γ ⊢[PRAAx] le (pw (succ S) e) (pw two e*pw S e) :=
      le_congr (.eqRefl _) (pw_mul_bases two S e) (pw_le_pw e s₂)
    exact le_trans (geometric_monomial_bound grid horizon p x)
      (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (fact e) (Common.mul_le_mul expand mass)))
  have atOne := cap one
  have atD := cap d
  have atNext := cap (succ d)
  rw [h1] at atOne
  rw [hd] at atD
  rw [hd'] at atNext
  have b₀ := mul_le_mul_left L mass
  have b₁ := mul_le_mul_left P atOne
  have b₂ := mul_le_mul_left S atD
  have layout : Γ ⊢[PRAAx] tailMass g N x ≐ (L*ap2 (sumF g.weight) N x+P*m one)+(S*m d+m (succ d)) := by
    simpa only [g,geometricGrid,hd,L,P,m,d] using tail_expand g N x
  have algebra : Γ ⊢[PRAAx] (L*Z+P*((fact one*pw two one)*(pw S one*Z)))+
      (S*((fact j*pw two j)*(pw S j*Z))+(fact (succ j)*pw two (succ j))*(pw S (succ j)*Z)) ≐
      tailCoefficient k*(L*Z) := by
    unfold tailCoefficient L P j
    ipra_lc (𝔞(pw S (k+k))*𝔞(fact one)*𝔞(pw two one)*𝔞 Z)*natEq (pw_one S) -
      (𝔞(fact one)*𝔞(pw two one)+𝔞(fact (k+k))*𝔞(pw two (k+k)))*𝔞 Z*natEq (pw_succ S (k+k))
  exact le_congr layout.eqSymm algebra (add_le_add₂ (add_le_add₂ b₀ b₁) (add_le_add₂ b₂ atNext))

/-- The explicit geometric moments pay the tail at both ends of the
window, leaving the two signed moment estimates and the stated size
threshold on the scale. -/
theorem geometric_moment_gap_at_threshold (grid : Grid) (horizon : PTm 1) (x b Bf Bg G : PTm n)
    (hS : Γ ⊢[PRAAx] le one (Grid.scalarAt grid.denominator x))
    (hN : Γ ⊢[PRAAx] le (Grid.scalarAt grid.denominator x+Grid.scalarAt grid.denominator x)
      (Grid.scalarAt horizon x))
    (ha : Γ ⊢[PRAAx] le one (Grid.scalarAt grid.scale x))
    (hUpos : Γ ⊢[PRAAx] le one (Grid.scalarAt grid.multiplier x))
    (hk : Γ ⊢[PRAAx] Grid.scalarAt grid.order x ≐ order b)
    (hU : Γ ⊢[PRAAx] Grid.scalarAt grid.multiplier x*Grid.scalarAt grid.denominator x ≐
      Grid.scalarAt grid.tolerance x*pw (Grid.scalarAt grid.scale x) b)
    (hc : Γ ⊢[PRAAx] le (Grid.scalarAt grid.place x)
      (Grid.scalarAt grid.multiplier x*pw (Grid.scalarAt grid.scale x) (num 12))) :
    let g := geometricGrid grid horizon
    let S := Grid.scalarAt grid.denominator x
    let N := Grid.scalarAt horizon x
    let k := Grid.scalarAt grid.order x
    let m := centralScale S N k
    (Γ ⊢[PRAAx] le (componentMoment g g.fpos N x) (componentMoment g g.fneg N x+Bf)) →
    (Γ ⊢[PRAAx] le (componentMoment g g.gneg N x) (componentMoment g g.gpos N x+Bg)) →
    (Γ ⊢[PRAAx] le (Bf+Bg) (S*m*G)) →
    (Γ ⊢[PRAAx] lt (G+two*Grid.scalarAt grid.growth x*(num 18*tailCoefficient k)) (Grid.scalarAt grid.scale x)) →
    (Γ ⊢[PRAAx] lt (ap2 (sumF g.paidColumn) N x) (ap2 (sumF g.targetColumn) N x)) := by
  intro g S N k m hf hg moments threshold
  let W := pw (succ S) N
  let T := tailCoefficient k
  have e : Γ ⊢[PRAAx] T*(pw S (succ (k+k))*(num 18*S*W)) ≐ S*m*(num 18*T) := by
    unfold m centralScale
    ipra_lc 𝔞 T * 𝔞 (num 18*S*W) * natEq (pw_succ S (k+k))
  have tails := le_congr (.eqRefl _) e (geometric_tail_mass_bound grid horizon x hS)
  exact geometric_moment_gap grid horizon x b Bf Bg G (num 18*T)
    hS hN ha hUpos hk hU hc hf hg moments tails threshold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaGeometricMoments
