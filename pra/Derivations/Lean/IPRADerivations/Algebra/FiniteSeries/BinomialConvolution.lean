import IPRADerivations.Algebra.FiniteSeries.Convolution
import IPRADerivations.Combinatorics.Binomial

/-! # Binomial convolution for divided-power coefficients

The coefficient of order m uses just the two prefixes through m.
The binomial coefficient acts by natural scaling in the coefficient system.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def binomialWeight (h : PTm 2) : PTm 2 :=
  let a := fstT (fstT (var 1))
  let m := sndT (sndT (var 1))
  coeffScale (fstT a) (sndT a) (binom m (var 0)) h

private theorem binomial_weight_at (h : PTm 2) (q F R S A B m i : PTm n) :
    Γ ⊢[PRAAx] inst2 (binomialWeight h) i (crossData q F R S A B m) ≐
      coeffScale q F (binom m i) (inst2 h i (crossData q F R S A B m)) := by
  ipra_eval [binomialWeight,crossData,subst_coeffScale,binom,bden,Analysis.Products.fact]

def binomialCross (f g : PTm 2) : PTm 2 := binomialWeight (crossBody f g)

theorem binomial_cross_at (f g : PTm 2) (q F R S A B m i : PTm n) :
    Γ ⊢[PRAAx] inst2 (binomialCross f g) i (crossData q F R S A B m) ≐
      coeffScale q F (binom m i) (coeffMul q F R S (inst2 f i A) (inst2 g (monus m i) B)) := by
  exact (binomial_weight_at _ _ _ _ _ _ _ _ _).eqTrans
    (scalar_right_congr _ _ _ (cross_at f g q F R S A B m i))

def binomialConvolution (f g : PTm 2) (q F R S A B m : PTm n) :=
  coeffSum (binomialCross f g) q F (succ m) (crossData q F R S A B m)
omit [Coefficients] in
ipra_subst binomialConvolution [subst_coeffSum,subst_crossData]

private def equalPrefix (g g' : PTm 2) (B B' m : PTm n) :=
  Fm.all (le (var 0) (Syn.shift m) ⟶
    inst2 g (var 0) (Syn.shift B) ≐ inst2 g' (var 0) (Syn.shift B'))
omit [Coefficients] in
ipra_subst equalPrefix [subst_inst2,Syn.subst_shift,Syn.shift_subst]

omit [Coefficients] in
private theorem equal_prefix_at {g g' : PTm 2} {B B' m i : PTm n}
    (h : Γ ⊢[PRAAx] equalPrefix g g' B B' m) (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] inst2 g i B ≐ inst2 g' i B' := by
  ipra_elim h at i with [hi] using [equalPrefix,subst_inst2]

theorem binomial_convolution_congr (f g f' g' : PTm 2) (q F R S A B A' B' m : PTm n)
    (ha : Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift m) ⟶
      inst2 f (var 0) (Syn.shift A) ≐ inst2 f' (var 0) (Syn.shift A')))
    (hb : Γ ⊢[PRAAx] Fm.all (le (var 0) (Syn.shift m) ⟶
      inst2 g (var 0) (Syn.shift B) ≐ inst2 g' (var 0) (Syn.shift B'))) :
    Γ ⊢[PRAAx] binomialConvolution f g q F R S A B m ≐
      binomialConvolution f' g' q F R S A' B' m := by
  apply fold_congr (binomialCross f g) (binomialCross f' g')
  change Γ ⊢[PRAAx] equalPrefix g g' B B' m at hb
  ipra_enter [hi] with [hb] using [subst_crossData,subst_equalPrefix]
  ipra_scope i sh Δ shifting [m]
  refine (binomial_cross_at _ _ _ _ _ _ _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (binomial_cross_at _ _ _ _ _ _ _ _ _ _).eqSymm)
  refine scalar_right_congr _ _ _ (mul_pair_congr _ _ _ _ (ha.allOpen.wk.impE (Common.le_of_lt_succ hi)) ?_)
  exact equal_prefix_at hb (Common.monus_le_self m' i)

#print axioms binomial_cross_at
#print axioms subst_binomialConvolution
#print axioms binomial_convolution_congr

end LeanProofs.IPRA.Algebra.FiniteSeries
