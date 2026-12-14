import IPRADerivations.Algebra.FiniteSeries.JetEuler

/-! # An Euler derivative given by a rectangular product of two sums

Index each differentiated summand by a pair in a rectangle, using
quotient and remainder. Terms of equal degree need no regrouping. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

private def rectangleBody (f g : PTm 2) : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let z := sndT (sndT (var 1))
  jetMul (fstT a) (sndT a) (fstT b) (sndT b) (fstT c)
    (inst2 f (quo (var 0) (sndT c)) (fstT z))
    (inst2 g (rem (var 0) (sndT c)) (sndT z))

private theorem rectangle_at (f g : PTm 2) (q F R S N k x y i : PTm n) :
    Γ ⊢[PRAAx] inst2 (rectangleBody f g) i (tripleData q F R S N k x y) ≐
      jetMul q F R S N (inst2 f (quo i k) x) (inst2 g (rem i k) y) := by
  ipra_eval [rectangleBody,tripleData,subst_jetMul,subst_inst2,quo,rem]
  have data := snd_pair (Γ := Γ) (pairT (pairT q F) (pairT R S)) (pairT (pairT N k) (pairT x y))
  exact jet_mul_congr _ _ _ _ _
    (congrInst2 f (congrAp2 quoF (.eqRefl i) data.fstE.sndE) data.sndE.fstE)
    (congrInst2 g (congrAp2 remF (.eqRefl i) data.fstE.sndE) data.sndE.sndE)

private theorem rectangle_sum (f g : PTm 2) (q F R S N m k x y : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] jetMul q F R S N (jetSum f q F N m x) (jetSum g q F N k y) ≐
      jetSum (rectangleBody f g) q F N (m*k) (tripleData q F R S N k x y) := by
  refine jet_sum_mul_sum _ _ _ _ _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [_hi] using [subst_jetProductRow,subst_tripleData]
  unfold jetProductRow
  ipra_enter [hj] using [subst_inst2,subst_jetMul,subst_tripleData]
  ipra_scope [i,j] sh Δ shifting [k]
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj)
  have dec := div_mod_unique_at pos (congrAdd (mul_comm i k') (.eqRefl j)) hj
  refine Prf.eqSymm ((rectangle_at _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_)
  exact jet_mul_congr _ _ _ _ _ (congrInst2 _ dec.andE₁ (.eqRefl _))
    (congrInst2 _ dec.andE₂ (.eqRefl _))

theorem jet_euler_rectangle (f g u : PTm 2) (q F R S N B m k x y z : PTm n)
    (hq : Γ ⊢[PRAAx] le one q)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m * Syn.shift k) ⟶
      let mul := jetMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S) (Syn.shift N)
      jetEuler (Syn.shift q) (Syn.shift F) (Syn.shift N) (inst2 u (var 0) (Syn.shift z)) ≐
        mul (mul (inst2 f (quo (var 0) (Syn.shift k)) (Syn.shift x))
          (inst2 g (rem (var 0) (Syn.shift k)) (Syn.shift y))) (Syn.shift B))) :
    let mul := jetMul q F R S N
    Γ ⊢[PRAAx] jetEuler q F N (jetSum u q F N (m*k) z) ≐
      mul (mul (jetSum f q F N m x) (jetSum g q F N k y)) B := by
  refine Prf.eqTrans ?_ (jet_mul_congr _ _ _ _ _ (rectangle_sum _ _ _ _ _ _ _ _ _ _ _ hq).eqSymm
    (.eqRefl _))
  refine jet_euler_sum_mul _ _ _ _ _ _ _ _ _ _ _ hq ?_
  ipra_enter [hi] using [subst_jetEuler,subst_inst2,subst_jetMul,subst_tripleData]
  exact (rows.allOpen.wk.impE hi).eqTrans
    (jet_mul_congr _ _ _ _ _ (rectangle_at _ _ _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _))

#print axioms jet_euler_rectangle

end LeanProofs.IPRA.Algebra.FiniteSeries
