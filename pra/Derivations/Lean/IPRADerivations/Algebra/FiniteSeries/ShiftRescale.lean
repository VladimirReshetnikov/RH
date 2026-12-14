import IPRADerivations.Algebra.FiniteSeries.RescaleProduct
import IPRADerivations.Algebra.FiniteSeries.OrderPower
import IPRADerivations.Algebra.FiniteSeries.ZeroSeries

/-! # Rescaling a jet with a prescribed order of vanishing

For a jet vanishing below degree a, multiply its j-th coefficient by
X^(j−a). The offsets add in products, even when X is a zero divisor.
The case a = 1 realizes T(Xz)/X without division.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def offsetRescaleBody : PTm 2 :=
  let u := fstT (fstT (var 1))
  let v := sndT (fstT (var 1))
  let w := fstT (sndT (var 1))
  let P := coeffPower (fstT u) (sndT u) (fstT v) (sndT v) (fstT w) (monus (var 0) (sndT w))
  coeffMul (fstT u) (sndT u) (fstT v) (sndT v) P (entry (sndT (sndT (var 1))) (var 0))

def offsetRescale (q F R S N X a T : PTm n) :=
  sequence offsetRescaleBody N (pairT (pairT (pairT q F) (pairT R S)) (pairT (pairT X a) T))
omit [Coefficients] in
ipra_subst offsetRescale [subst_sequence]

theorem offset_rescale_at (q F R S N X a T j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (offsetRescale q F R S N X a T) j ≐
      coeffMul q F R S (coeffPower q F R S X (monus j a)) (entry T j) := by
  refine (sequence_decode offsetRescaleBody hj).eqTrans ?_
  ipra_eval [offsetRescaleBody,subst_coeffMul,subst_coeffPower,subst_entry]

theorem offset_rescale_vanish (q F R S N X a T b : PTm n)
    (low : Γ ⊢[PRAAx] jetVanish q F N T b) :
    Γ ⊢[PRAAx] jetVanish q F N (offsetRescale q F R S N X a T) b := by
  unfold jetVanish
  ipra_enter [hi,early] with [low] using [subst_offsetRescale,subst_jetVanish]
  refine (offset_rescale_at _ _ _ _ _ _ _ _ _ hi).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_vanish_at _ _ _ _ _ _ low hi early)).eqTrans
    (empty_product _ _ _ _ _)

omit [Coefficients] in
private theorem split_degree (m i a b : PTm n) (hi : Γ ⊢[PRAAx] le i m)
    (ha : Γ ⊢[PRAAx] le a i) (hb : Γ ⊢[PRAAx] le b (monus m i)) :
    Γ ⊢[PRAAx] monus m (a+b) ≐ monus i a + monus (monus m i) b := by
  refine (congrMonus ?_ (.eqRefl _)).eqTrans (add_monus _ _)
  refine (eq_add_of_le hi).eqTrans ((congrAdd (eq_add_of_le ha) (eq_add_of_le hb)).eqTrans ?_)
  ipra_ring

private theorem offset_rescale_pair (q F R S N X a b A B m i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetVanish q F N A a) (hB : Γ ⊢[PRAAx] jetVanish q F N B b)
    (hm : Γ ⊢[PRAAx] lt m N) (hi : Γ ⊢[PRAAx] le i m) :
    let D := offsetRescale q F R S N X
    Γ ⊢[PRAAx] coeffMul q F R S (coeffPower q F R S X (monus m (a+b)))
      (convolutionPair q F R S A B m i) ≐ convolutionPair q F R S (D a A) (D b B) m i := by
  intro D
  have l := lt_of_le_of_lt hi hm
  have r := lt_of_le_of_lt (Common.monus_le_self m i) hm
  unfold convolutionPair
  refine Prf.eqTrans ?_ (mul_pair_congr _ _ _ _ (offset_rescale_at _ _ _ _ _ _ _ _ _ l)
    (offset_rescale_at _ _ _ _ _ _ _ _ _ r)).eqSymm
  refine Prf.eqTrans ?_ (coeff_mul_interchange _ _ _ _ _ _ _ _ hq hF hR)
  ipra_cases (lt_or_le i a) as [early,ha] with [hq,hF,hR,hA,hB,l,r,hi]
  · have nil := jet_vanish_at _ _ _ _ _ _ hA l early
    ipra_rw [nil,empty_left_product,empty_product,empty_product] using [subst_coeffMul]
  ipra_cases (lt_or_le (monus m i) b) as [early,hb] with [hq,hF,hR,hB,r,hi,ha]
  · have nil := jet_vanish_at _ _ _ _ _ _ hB r early
    ipra_rw [nil,empty_product,empty_product,empty_product] using [subst_coeffMul]
  refine mul_pair_congr _ _ _ _ ?_ (.eqRefl _)
  exact (coeff_power_congr _ _ _ _ (.eqRefl _) (split_degree _ _ _ _ hi ha hb)).eqTrans
    (coeff_power_add _ _ _ _ _ _ _ hq hF hR)

theorem offset_rescale_mul (q F R S N X a b A B : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetVanish q F N A a) (hB : Γ ⊢[PRAAx] jetVanish q F N B b) :
    let D := offsetRescale q F R S N X
    Γ ⊢[PRAAx] D (a+b) (jetMul q F R S N A B) ≐ jetMul q F R S N (D a A) (D b B) := by
  dsimp only
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hm] with [hq,hF,hR,hA,hB] using [subst_offsetRescale,subst_jetMul,subst_jetVanish,pw]
  refine (offset_rescale_at _ _ _ _ _ _ _ _ _ hm).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_mul_at _ _ _ _ _ _ _ _ hm)).eqTrans ?_
  refine Prf.eqTrans ?_ (jet_mul_at _ _ _ _ _ _ _ _ hm).eqSymm
  refine fold_product _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) ?_
  ipra_enter [hi] with [hq,hF,hR,hA,hB,hm] using [subst_offsetRescale,subst_jetVanish,
    subst_crossData,subst_coeffPower,pw]
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (convolution_pair_at _ _ _ _ _ _ _ _)).eqTrans ?_
  refine Prf.eqTrans ?_ (convolution_pair_at _ _ _ _ _ _ _ _).eqSymm
  exact offset_rescale_pair _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR hA hB hm (Common.le_of_lt_succ hi)

theorem offset_rescale_unit (q F R S N X a : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let U := jetUnit q F R S N
    Γ ⊢[PRAAx] offsetRescale q F R S N X a U ≐ U := by
  dsimp only
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR] using [subst_offsetRescale,subst_jetUnit,pw]
  refine (offset_rescale_at _ _ _ _ _ _ _ _ _ hi).eqTrans ?_
  unfold jetUnit jetConst
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) (sequence_decode constantBody hi)).eqTrans ?_
  refine Prf.eqTrans ?_ (sequence_decode constantBody hi).eqSymm
  ipra_cases (zero_or_succ (var 0)) as [z,s] with [hq,hF,hR]
  · ipra_rw [z,constant_zero,zero_monus,coeff_power_zero] using [subst_coeffMul,subst_inst2,subst_coeffPower]
    exact unit_square _ _ _ _ hq hF hR
  · ipra_rw [s,constant_succ] using [subst_coeffMul,subst_inst2,subst_coeffPower]
    exact empty_product _ _ _ _ _

theorem offset_rescale_power (q F R S N X a T m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F N T a) :
    Γ ⊢[PRAAx] offsetRescale q F R S N X (a*m) (jetPower q F R S N T m) ≐
      jetPower q F R S N (offsetRescale q F R S N X a T) m := by
  ipra_induct m using [subst_offsetRescale,subst_jetPower]
  · ipra_rw [jet_power_zero,jet_power_zero] using [subst_offsetRescale]
    exact offset_rescale_unit _ _ _ _ _ _ _ hq hF hR
  · ipra_step [ih] with [hq,hF,hR,low] using [subst_offsetRescale,subst_jetVanish,subst_jetPower,pw]
    ipra_rw [mul_succ,jet_power_succ,jet_power_succ] using [subst_offsetRescale]
    exact (offset_rescale_mul _ _ _ _ _ _ _ _ _ _ hq hF hR
      (jet_vanish_power _ _ _ _ _ _ _ _ low) low).eqTrans (jet_mul_congr _ _ _ _ _ ih (.eqRefl _))

omit [Coefficients] in
private theorem split_difference (a b i : PTm n)
    (hab : Γ ⊢[PRAAx] le a b) (hi : Γ ⊢[PRAAx] le b i) :
    Γ ⊢[PRAAx] monus i a ≐ monus b a + monus i b := by
  refine (congrMonus ?_ (.eqRefl _)).eqTrans (add_monus _ _)
  refine (eq_add_of_le hi).eqTrans ((congrAdd (eq_add_of_le hab) (.eqRefl _)).eqTrans ?_)
  ipra_ring

theorem offset_rescale_extract (q F R S N X a b T : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hab : Γ ⊢[PRAAx] le a b) (low : Γ ⊢[PRAAx] jetVanish q F N T b) :
    Γ ⊢[PRAAx] offsetRescale q F R S N X a T ≐
      jetAct q F R S N (coeffPower q F R S X (monus b a)) (offsetRescale q F R S N X b T) := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hq,hF,hR,hab,low] using [subst_offsetRescale,subst_coeffPower,subst_jetAct,
    subst_jetVanish,pw]
  refine (offset_rescale_at _ _ _ _ _ _ _ _ _ hi).eqTrans (Prf.eqTrans ?_
    (jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm)
  refine Prf.eqTrans ?_ (mul_pair_congr _ _ _ _ (.eqRefl _) (offset_rescale_at _ _ _ _ _ _ _ _ _ hi)).eqSymm
  refine Prf.eqTrans ?_ (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR)
  ipra_scope i sh Δ shifting [b]
  ipra_cases (lt_or_le i b') as [early,late] with [hq,hF,hR,hab,low,hi]
  · have nil := jet_vanish_at _ _ _ _ _ _ low hi early
    ipra_rw [nil,empty_product,empty_product] using [subst_coeffMul]
  refine mul_pair_congr _ _ _ _ ?_ (.eqRefl _)
  exact (coeff_power_congr _ _ _ _ (.eqRefl _) (split_difference _ _ _ hab late)).eqTrans
    (coeff_power_add _ _ _ _ _ _ _ hq hF hR)

def shiftRescale (q F R S N X T : PTm n) := offsetRescale q F R S N X one T
omit [Coefficients] in
ipra_subst shiftRescale [subst_offsetRescale]

theorem shift_rescale_at (q F R S N X T j : PTm n) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] entry (shiftRescale q F R S N X T) j ≐
      coeffMul q F R S (coeffPower q F R S X (monus j one)) (entry T j) :=
  offset_rescale_at _ _ _ _ _ _ _ _ _ hj

theorem shift_rescale_power (q F R S N X T m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (low : Γ ⊢[PRAAx] jetVanish q F N T one) :
    Γ ⊢[PRAAx] shiftRescale q F R S N X (jetPower q F R S N T m) ≐
      jetAct q F R S N (coeffPower q F R S X (monus m one))
        (jetPower q F R S N (shiftRescale q F R S N X T) m) := by
  ipra_cases (zero_or_succ m) as [z,s] with [hq,hF,hR,low]
  · ipra_rw [z,zero_monus,jet_power_zero,jet_power_zero,coeff_power_zero]
      using [subst_shiftRescale,subst_jetPower,subst_jetAct,subst_coeffPower]
    exact (offset_rescale_unit _ _ _ _ _ _ _ hq hF hR).eqTrans
      (jet_act_unit_square _ _ _ _ _ hq hF hR).eqSymm
  have pos := le_congr (.eqRefl _) s.eqSymm (Common.one_le_succ _)
  have vanish := jet_vanish_power q F R S N T one m low
  have product := offset_rescale_power q F R S N X one T m hq hF hR low
  ipra_rw [one_mul] at vanish using [subst_jetVanish]
  ipra_rw [one_mul] at product using [subst_offsetRescale]
  exact (offset_rescale_extract _ _ _ _ _ _ _ _ _ hq hF hR pos vanish).eqTrans
    (jet_act_congr _ _ _ _ _ (.eqRefl _) product)

#print axioms subst_offsetRescale
#print axioms offset_rescale_at
#print axioms offset_rescale_vanish
#print axioms offset_rescale_mul
#print axioms offset_rescale_unit
#print axioms offset_rescale_power
#print axioms offset_rescale_extract
#print axioms subst_shiftRescale
#print axioms shift_rescale_at
#print axioms shift_rescale_power

end LeanProofs.IPRA.Algebra.FiniteSeries
