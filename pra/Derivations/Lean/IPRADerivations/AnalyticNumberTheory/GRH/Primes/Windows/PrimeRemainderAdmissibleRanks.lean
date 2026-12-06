import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderAdmissibleScale

/-! The original rank and field exponent choices are bounded integer
searches at the ordinary near cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderAdmissibleRanks

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH (blog blog_le_of_succ lt_blog_all)
open CenteredGeometricPrimeMoment (Data stored_harmonic_slope_bounds withHarmonicSlope)
open PrimeRemainderAdmissibleScale (cutoff_log_dyadic_bounds)
open PrimeRemainderHarmonicBound (logNum)
open SignedGammaWindowSelection.Grid (scalarAt)
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_absorb)
open GaussianRationalHorner (positive_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def coverBody : PTm 2 :=
  monus (sndT (var 1)) (pw (fstT (var 1)) (var 0))

private def leastExponent (b x : PTm n) : PTm n :=
  Search.mu coverBody (succ x) (pairT b x)

private theorem cover_at (b x i : PTm n) :
    Γ ⊢[PRAAx] inst2 coverBody i (pairT b x) ≐ monus x (pw b i) := by
  simp only [coverBody,inst2,PTm.subst_monus,subst_fstT,subst_sndT,pw,subst_ap2,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrMonus (snd_pair b x) (congrAp2 powF (.eqRefl i) (fst_pair b x))

private theorem least_exponent_found (b x : PTm n) (hb : Γ ⊢[PRAAx] le two b) :
    Γ ⊢[PRAAx] le x (pw b (leastExponent b x)) ⋏ le (leastExponent b x) x := by
  have candidate : Γ ⊢[PRAAx] inst2 coverBody x (pairT b x) ≐ zero :=
    (cover_at b x x).eqTrans (le_trans (amplitude_absorb x) (pw_le_pw x hb))
  have found := Search.search_found (N := succ x) candidate (le_refl (succ x))
  exact .andI ((cover_at b x (leastExponent b x)).eqSymm.eqTrans found.andE₂.andE₁) found.andE₂.andE₂

private theorem earlier_power_lt (b x j : PTm n) (hj : Γ ⊢[PRAAx] lt j (leastExponent b x)) :
    Γ ⊢[PRAAx] lt (pw b j) x := by
  have absent := Search.search_minimal (f := coverBody) (N := succ x) (x := pairT b x) hj
  refine .orE (lt_or_le (pw b j) x) Prf.hyp0 ?_
  exact .botE _ (.impE absent.wk ((cover_at b x j).eqTrans Prf.hyp0))

private theorem least_exponent_le (b x j : PTm n)
    (cover : Γ ⊢[PRAAx] le x (pw b j)) :
    Γ ⊢[PRAAx] le (leastExponent b x) j := by
  refine .orE (lt_or_le j (leastExponent b x)) ?_ Prf.hyp0
  exact le_lt_absurd _ cover.wk (earlier_power_lt b x j Prf.hyp0)

private theorem least_power_upper (b x : PTm n)
    (hb : Γ ⊢[PRAAx] le two b) (hx : Γ ⊢[PRAAx] le one x) :
    Γ ⊢[PRAAx] le (pw b (leastExponent b x)) (b*x) := by
  let e := leastExponent b x
  have hb1 := le_trans (Common.one_le_succ one) hb
  refine .orE (zero_or_succ e) ?_ ?_
  · let Δ := (e ≐ zero) :: Γ
    have zeroIndex : Δ ⊢[PRAAx] e ≐ zero := Prf.hyp0
    have read : Δ ⊢[PRAAx] pw b e ≐ one :=
      (congrAp2 powF zeroIndex (.eqRefl b)).eqTrans (pw_zero b)
    exact le_congr read.eqSymm (.eqRefl _) (positive_product b x hb1.wk hx.wk)
  · let Δ := (e ≐ succ (pred e)) :: Γ
    have pos : Δ ⊢[PRAAx] e ≐ succ (pred e) := Prf.hyp0
    have previous : Δ ⊢[PRAAx] lt (pred e) e := le_congr (.eqRefl _) pos.eqSymm (le_refl _)
    have power := (congrAp2 powF pos (.eqRefl b)).eqTrans (pw_succ b (pred e))
    exact le_congr power.eqSymm (mul_comm x b)
      (mul_le_mul_right b (le_of_lt (earlier_power_lt b x (pred e) previous)))

/-- The least power of two above the original square-root threshold. -/
def nearRank (x : PTm n) : PTm n := pw two (leastExponent (num 4) x)

/-- The least power of three covering the fifth power of the near cutoff. -/
def auxiliaryRank (x : PTm n) : PTm n := pw (num 3) (leastExponent (num 3) (pw x (num 5)))

def fieldExponent (x : PTm n) : PTm n := num 22*leastExponent (num 4) x

private theorem square_near_rank (x : PTm n) :
    Γ ⊢[PRAAx] nearRank x*nearRank x ≐ pw (num 4) (leastExponent (num 4) x) := by
  let e := leastExponent (num 4) x
  exact (pw_mul_bases two two e).eqSymm.eqTrans (congrAp2 powF (.eqRefl e) (by ipra_ring))

/-- The exact choices satisfy the original rank intervals and the field
identity, expressed on natural numbers. -/
theorem admissible_rank_bounds (x : PTm n) (hx : Γ ⊢[PRAAx] le one x) :
    let m := nearRank x
    let r := auxiliaryRank x
    let s := fieldExponent x
    Γ ⊢[PRAAx] le x (m*m) ⋏ le (m*m) (num 4*x) ⋏
      le (pw x (num 5)) r ⋏ le r (num 3*pw x (num 5)) ⋏ pw two s ≐ pw m (num 22) := by
  intro m r s
  have four : Γ ⊢[PRAAx] le two (num 4) := le_of_eq_add (d := two) (by ipra_ring)
  have three : Γ ⊢[PRAAx] le two (num 3) := le_succ_self two
  have square := square_near_rank (Γ := Γ) x
  have hM := le_congr (.eqRefl x) square.eqSymm (least_exponent_found (num 4) x four).andE₁
  have mTop := le_congr square.eqSymm (.eqRefl _) (least_power_upper (num 4) x four hx)
  have hR := (least_exponent_found (num 3) (pw x (num 5)) three).andE₁
  have rTop := least_power_upper (num 3) (pw x (num 5)) three (pw_one_le hx _)
  have sRead : Γ ⊢[PRAAx] pw two s ≐ pw m (num 22) :=
    (congrAp2 powF (mul_comm _ _) (.eqRefl two)).eqTrans (pw_pow two _ (num 22)).eqSymm
  exact .andI hM (.andI mTop (.andI hR (.andI rTop sRead)))

theorem near_rank_minimal (x j : PTm n) (cover : Γ ⊢[PRAAx] le x (pw two j*pw two j)) :
    Γ ⊢[PRAAx] le (nearRank x) (pw two j) := by
  have read : Γ ⊢[PRAAx] pw two j*pw two j ≐ pw (num 4) j :=
    (pw_mul_bases two two j).eqSymm.eqTrans (congrAp2 powF (.eqRefl j) (by ipra_ring))
  exact pw_le_pw_exp (Common.one_le_succ one) (least_exponent_le (num 4) x j (le_congr (.eqRefl x) read cover))

theorem auxiliary_rank_minimal (x j : PTm n) (cover : Γ ⊢[PRAAx] le (pw x (num 5)) (pw (num 3) j)) :
    Γ ⊢[PRAAx] le (auxiliaryRank x) (pw (num 3) j) :=
  pw_le_pw_exp (Common.one_le_succ two) (least_exponent_le (num 3) (pw x (num 5)) j cover)

/-- The original sixth-power bound on the place ratio at the smaller
scale pays the extra modulus factor of the configured window. -/
theorem place_ratio_payment (a a₀ U V q : PTm n)
    (scale : Γ ⊢[PRAAx] le a₀ a)
    (places : Γ ⊢[PRAAx] le V (U*pw a₀ (num 6)))
    (modulus : Γ ⊢[PRAAx] le q (pw a (num 6))) :
    Γ ⊢[PRAAx] le (V*q) (U*pw a (num 12)) := by
  have ratio := le_trans places (mul_le_mul_left U (pw_le_pw (num 6) scale))
  have powers : Γ ⊢[PRAAx] pw a (num 6)*pw a (num 6) ≐ pw a (num 12) :=
    (pw_add a (num 6) (num 6)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl a))
  exact le_congr (.eqRefl _) ((mul_assoc U _ _).eqTrans (congrMul (.eqRefl U) powers))
    (Common.mul_le_mul ratio modulus)

/-- Bound the field exponent by the literal binary logarithm of the near cutoff. -/
theorem field_exponent_binary_bound (x : PTm n) :
    Γ ⊢[PRAAx] le (fieldExponent x) (num 11*blog x+num 22) := by
  let k := blog x
  let j := quo k two
  have baseEq : Γ ⊢[PRAAx] pw two two ≐ num 4 := pw_numeral 2 2
  have powEq : Γ ⊢[PRAAx] pw two (two*succ j) ≐ pw (num 4) (succ j) :=
    (pw_pow two two (succ j)).eqSymm.eqTrans (congrAp2 powF (.eqRefl _) baseEq)
  have cover := le_congr (.eqRefl x) powEq (le_of_lt (lt_of_lt_of_le (lt_blog_all x)
    (pw_le_pw_exp (Common.one_le_succ one) (Division.lt_mul_succ_quo (.eqRefl two)))))
  have bound := least_exponent_le (num 4) x (succ j) cover
  have q := Division.mul_quo_le (Γ := Γ) (x := k) (.eqRefl two)
  have scaled : Γ ⊢[PRAAx] le (num 22*succ j) (num 11*k+num 22) :=
    le_congr (by ipra_ring) (.eqRefl _) (add_le_add_right (num 22) (mul_le_mul_left (num 11) q))
  exact le_trans (mul_le_mul_left (num 22) bound) scaled

/-- The field exponent is at most 32 times the actual finite harmonic
logarithm once its lower dyadic rounding error is paid. -/
theorem field_exponent_log_bound (x M F : PTm n)
    (hM : Γ ⊢[PRAAx] le one M)
    (hBit : Γ ⊢[PRAAx] le (num 8) (blog x))
    (hx : Γ ⊢[PRAAx] le one x)
    (hRound : Γ ⊢[PRAAx] le (two*(M*pw two (blog x))) F) :
    Γ ⊢[PRAAx] le (fieldExponent x*F) (num 32*logNum M F x) := by
  let k := blog x
  let v := logNum M F x
  let s := fieldExponent x
  have lower := (cutoff_log_dyadic_bounds M F x k (succ k) hM (blog_le_of_succ (Common.pos_of_one_le hx))
    (le_of_lt (lt_blog_all x))).andE₁
  have scale : Γ ⊢[PRAAx] le (k*F) (two*v+F) :=
    le_trans lower (add_le_add_left (two*v) hRound)
  have literal : Γ ⊢[PRAAx] le (num 38) (num 5*num 8) :=
    le_of_eq_add (d := two) (by ipra_ring)
  have room := le_trans literal (mul_le_mul_left (num 5) hBit)
  have spare : Γ ⊢[PRAAx] le (s+num 16) (num 16*k) :=
    le_trans (add_le_add_right (num 16) (field_exponent_binary_bound x))
      (le_congr (by ipra_ring) (by ipra_ring) (add_le_add_left (num 11*k) room))
  have cost : Γ ⊢[PRAAx] le (s*F+num 16*F) (num 32*v+num 16*F) :=
    le_trans (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right F spare))
      (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 16) scale))
  exact le_of_add_le_add_right cost

/-- The selected log observation lies above twice the smaller scale
used to choose the fixed places, and below the original fourth power. -/
theorem selected_log_for_fixed_places (data : Data) (i x : PTm n)
    (ha : Γ ⊢[PRAAx] le (num 4) (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.mesh x))
    (hL : Γ ⊢[PRAAx] le (scalarAt data.arithmetic.mesh x*succ (scalarAt data.grid.denominator x))
      (scalarAt data.arithmetic.horizon x))
    (left : Γ ⊢[PRAAx] le (scalarAt data.grid.denominator x*pw (scalarAt data.grid.scale x) two)
      (pw (scalarAt data.grid.scale x) (num 3)*i))
    (right : Γ ⊢[PRAAx] le (pw (scalarAt data.grid.scale x) (num 3)*i)
      (pw (scalarAt data.grid.scale x) (num 4)*scalarAt data.grid.denominator x)) :
    let a := scalarAt data.grid.scale x
    let F := fact (scalarAt data.arithmetic.horizon x)
    let W := i*scalarAt (withHarmonicSlope data).logSlope x
    Γ ⊢[PRAAx] le (two*a*F) W ⋏ le W (pw a (num 4)*F) := by
  intro a F W
  let S := scalarAt data.grid.denominator x
  have slope := stored_harmonic_slope_bounds data x hM hL
  have ds : Γ ⊢[PRAAx] le (succ S) (two*S) :=
    le_congr (succ_eq_add_one S).eqSymm (by ipra_ring) (add_le_add_left S hS)
  have regroup : Γ ⊢[PRAAx] a*(S*a*F) ≐ S*pw a two*F :=
    (by ipra_ring : Γ ⊢[PRAAx] a*(S*a*F) ≐ S*(a*a)*F).eqTrans
      (congrMul (congrMul (.eqRefl S) (Common.pw_two a).eqSymm) (.eqRefl F))
  have weight : Γ ⊢[PRAAx] le ((succ S)*(two*a*F)) (S*pw a two*F) :=
    le_trans (mul_le_mul_right (two*a*F) ds)
      (le_congr (by ipra_ring) regroup (mul_le_mul_right (S*a*F) ha))
  have lower : Γ ⊢[PRAAx] le (succ S*(two*a*F)) (succ S*W) :=
    le_trans weight (le_trans (mul_le_mul_right F left)
      (le_congr (by ipra_ring) (by unfold W; ipra_ring) (mul_le_mul_right i slope.andE₁)))
  have upper : Γ ⊢[PRAAx] le (S*W) (S*(pw a (num 4)*F)) :=
    le_trans (le_congr (by unfold W; ipra_ring) (by ipra_ring) (mul_le_mul_right i slope.andE₂))
      (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right F right))
  exact .andI (Common.mul_cancel_le (Common.one_le_succ S) lower) (Common.mul_cancel_le hS upper)

/-- The original ternary place period is the least power of three
strictly above `27*s`. -/
def placePeriodExponent (s : PTm n) : PTm n := leastExponent (num 3) (succ (num 27*s))

def placePeriod (s : PTm n) : PTm n := pw (num 3) (placePeriodExponent s)

theorem place_period_bounds (s : PTm n) (hs : Γ ⊢[PRAAx] le one s) :
    Γ ⊢[PRAAx] lt (num 27*s) (placePeriod s) ⋏ le (placePeriod s) (num 81*s) := by
  let Y := num 27*s
  let e := leastExponent (num 3) (succ Y)
  have lo : Γ ⊢[PRAAx] lt Y (placePeriod s) :=
    (least_exponent_found (num 3) (succ Y) (le_succ_self two)).andE₁
  have hi : Γ ⊢[PRAAx] le (placePeriod s) (num 81*s) := by
    refine .orE (zero_or_succ e) ?_ ?_
    · let Δ := (e ≐ zero) :: Γ
      have ez : Δ ⊢[PRAAx] e ≐ zero := Prf.hyp0
      have read : Δ ⊢[PRAAx] placePeriod s ≐ one := (congrAp2 powF ez (.eqRefl _)).eqTrans (pw_zero _)
      exact le_congr read.eqSymm (.eqRefl _) (positive_product _ _ (Common.one_le_succ (num 80)) hs.wk)
    · let Δ := (e ≐ succ (pred e)) :: Γ
      have en : Δ ⊢[PRAAx] e ≐ succ (pred e) := Prf.hyp0
      have earlier : Δ ⊢[PRAAx] lt (pred e) e := le_congr (.eqRefl _) en.eqSymm (le_refl _)
      have covered := Common.le_of_lt_succ (earlier_power_lt (num 3) (succ Y) (pred e) earlier)
      have read : Δ ⊢[PRAAx] placePeriod s ≐ pw (num 3) (pred e)*num 3 :=
        (congrAp2 powF en (.eqRefl _)).eqTrans (pw_succ _ _)
      have top : Δ ⊢[PRAAx] Y*num 3 ≐ num 81*s := by unfold Y; ipra_ring
      exact le_congr read.eqSymm top (mul_le_mul_right (num 3) covered)
  exact .andI lo hi

theorem place_period_minimal (s i : PTm n) (bound : Γ ⊢[PRAAx] lt (num 27*s) (pw (num 3) i)) :
    Γ ⊢[PRAAx] le (placePeriod s) (pw (num 3) i) :=
  pw_le_pw_exp (Common.one_le_succ two) (least_exponent_le (num 3) (succ (num 27*s)) i bound)

def sparsityCutoff (x : PTm n) : PTm n :=
  monus (succ (auxiliaryRank x)) (nearRank x)*(num 5*auxiliaryRank x)

/-- The actual rank programs pay the strict modulus-size condition
for the sparse places. The scale guard uses the finite near logarithm. -/
theorem sparsity_order_room (x M F : PTm n)
    (hx : Γ ⊢[PRAAx] le one x) (hs : Γ ⊢[PRAAx] le one (fieldExponent x))
    (hF : Γ ⊢[PRAAx] le one F)
    (field : Γ ⊢[PRAAx] le (fieldExponent x*F) (num 32*logNum M F x))
    (logCap : Γ ⊢[PRAAx] le (num 1000000*logNum M F x) (x*F)) :
    Γ ⊢[PRAAx] lt (two*placePeriod (fieldExponent x)*(sparsityCutoff x+one)) (pw two (fieldExponent x)) := by
  let m := nearRank x
  let r := auxiliaryRank x
  let s := fieldExponent x
  let l := placePeriod s
  let v := logNum M F x
  let P := pw x (num 10)
  let Q := pw x (num 11)
  let L := sparsityCutoff x
  let A := two*l*(L+one)
  have ranks := admissible_rank_bounds x hx
  have period : Γ ⊢[PRAAx] le l (num 81*s) := (place_period_bounds s hs).andE₂
  have ltLog : Γ ⊢[PRAAx] le (two*l*F) (num 5184*v) :=
    le_trans (mul_le_mul_right F (mul_le_mul_left two period))
      (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left (num 162) field))
  have lSize : Γ ⊢[PRAAx] le (num 1000000*(two*l)) (num 5184*x) :=
    Common.mul_cancel_le hF (le_congr (by ipra_ring) (by ipra_ring)
      (le_trans (mul_le_mul_left (num 1000000) ltLog)
        (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (num 5184) logCap))))
  have hm : Γ ⊢[PRAAx] le one m := pw_one_le (Common.one_le_succ one) _
  have included : Γ ⊢[PRAAx] le (succ r) (m+r) :=
    le_congr ((add_comm one r).eqTrans (succ_eq_add_one r).eqSymm) (.eqRefl _) (add_le_add_right r hm)
  have endIndex : Γ ⊢[PRAAx] le (monus (succ r) m) r := Order.monus_le_of_le_add included
  have half : Γ ⊢[PRAAx] le L (num 5*(r*r)) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_right (num 5*r) endIndex)
  have twiceFive : Γ ⊢[PRAAx] pw x (num 5)*pw x (num 5) ≐ P :=
    (pw_add x (num 5) (num 5)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _))
  have square : Γ ⊢[PRAAx] le (r*r) (num 9*P) :=
    le_congr (.eqRefl _) ((by ipra_ring : Γ ⊢[PRAAx] (num 3*pw x (num 5))*(num 3*pw x (num 5)) ≐
      num 9*(pw x (num 5)*pw x (num 5))).eqTrans (congrMul (.eqRefl _) twiceFive))
      (Common.mul_le_mul ranks.andE₂.andE₂.andE₂.andE₁ ranks.andE₂.andE₂.andE₂.andE₁)
  have lBound : Γ ⊢[PRAAx] le L (num 45*P) :=
    le_trans half (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (num 5) square))
  have hp : Γ ⊢[PRAAx] le one P := pw_one_le hx (num 10)
  have limit : Γ ⊢[PRAAx] le (L+one) (num 46*P) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ lBound hp)
  have powStep : Γ ⊢[PRAAx] x*P ≐ Q := (mul_comm x P).eqTrans (pw_succ x (num 10)).eqSymm
  have cap : Γ ⊢[PRAAx] le (num 1000000*A) (num 238464*Q) :=
    le_congr (by unfold A; ipra_ring) ((by ipra_ring : Γ ⊢[PRAAx] (num 5184*x)*(num 46*P) ≐
      num 238464*(x*P)).eqTrans (congrMul (.eqRefl _) powStep)) (Common.mul_le_mul lSize limit)
  have numeric : Γ ⊢[PRAAx] lt (num 238464) (num 1000000) :=
    le_of_eq_add (d := num 761535) (by ipra_ring)
  have strict : Γ ⊢[PRAAx] lt (num 1000000*A) (num 1000000*Q) :=
    lt_of_le_of_lt cap (Order.mul_lt_mul_right (pw_one_le hx _) numeric)
  have room : Γ ⊢[PRAAx] lt A Q := by
    refine .orE (lt_or_le A Q) Prf.hyp0 ?_
    exact le_lt_absurd _ (mul_le_mul_left (num 1000000) Prf.hyp0) strict.wk
  have pwRead : Γ ⊢[PRAAx] pw (m*m) (num 11) ≐ pw two s :=
    ((congrAp2 powF (.eqRefl _) (Common.pw_two m).eqSymm).eqTrans (pw_pow m two (num 11))).eqTrans
      ((congrAp2 powF (by ipra_ring) (.eqRefl m)).eqTrans ranks.andE₂.andE₂.andE₂.andE₂.eqSymm)
  exact lt_of_lt_of_le room (le_congr (.eqRefl Q) pwRead (pw_le_pw (num 11) ranks.andE₁))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderAdmissibleRanks
