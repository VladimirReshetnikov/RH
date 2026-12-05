import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.GaussianDyadicRowTail
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterDyadicRate
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.RetainedMobiusCutoffInverse

/-! Dyadic decay for the actual Dirichlet and positive/negative Möbius
rows. It depends on the gap from one, even when the input fraction has a
very large unreduced denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedWeightedDyadicRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open GeneratedExponentTables (count subst_count)
open ChangedLevelPrimeFactor (primeSample)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono bounded_radius_mono_same)
open GaussianRationalMetric (bounded)
open GaussianRationalHorner (positive_product)
open GaussianRationalReciprocal (bounded_product bound_congr)
open RetainedMobiusReciprocal (row data subst_data row_at)
open GaussianMobiusHyperbola (plain weighted plain_at weighted_at)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianDyadicRowTail (cutoff subst_cutoff rows)
open RawCharacterDyadicRate (weight gap subst_gap)
variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Use a single choice of the real-part margin for all three actual
rows appearing in a rectangular product for the Dirichlet inverse. -/
def factor (s : Option Bool) : PTm 2 :=
  match s with
  | none => plain row
  | some pos => weighted pos row

private theorem point (s : Option Bool) (q o c K p a b u v den B N r rate : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hp : Γ ⊢[PRAAx] le (num 7) p) (hb : Γ ⊢[PRAAx] le one b)
    (hg : Γ ⊢[PRAAx] gap rate a b) (hd : Γ ⊢[PRAAx] le one den)
    (hN : Γ ⊢[PRAAx] le (cutoff rate r) N) :
    let x := data q o c K p a b u v den
    Γ ⊢[PRAAx] bounded (inst2 (factor s) N (pairT B x)) two (N*unit r) := by
  let x := data q o c K p a b u v den
  let D := N*unit r
  have hn := le_trans (unit_positive (r*rate)) hN
  have hD := positive_product _ _ hn (unit_positive r)
  have z := RawCharacterRightStripTail.factor_of_weight D q o c K p N a b u v den (Common.pos_of_one_le hq) ho
    hc hp hn hD (weight r rate K a b N hb hg hN) hd
  have simpler : Γ ⊢[PRAAx] bounded (inst2 row N x) two D := by
    apply bound_congr (row_at q o c K p a b u v den N).eqSymm (.eqRefl _) (.eqRefl _)
    exact bounded_radius_mono _ _ _ two D (positive_product _ _ (Common.one_le_succ (num 15)) hD) hD
      (le_congr (.eqRefl _) (by dsimp only [D]; ipra_ring) (mul_le_mul_right D
        (le_of_eq_add (d := num 15) (by ipra_ring) : Γ ⊢[PRAAx] le (num 17) (two*num 16)))) z
  cases s with
  | none => exact bound_congr (plain_at row B x N).eqSymm (.eqRefl _) (.eqRefl _) simpler
  | some pos =>
    have bit : Γ ⊢[PRAAx] le (GaussianMobiusReciprocal.part pos B N) one := by
      cases pos
      · exact le_trans (le_add_left _ _) (Mobius.mu_parts_le_one B N)
      · exact le_trans (le_add_right _ _) (Mobius.mu_parts_le_one B N)
    have scalar := bounded_radius_mono_same (le_refl one) bit
      (radius_bounded (Γ := Γ) (GaussianMobiusReciprocal.part pos B N) one (le_refl one))
    exact bound_congr (weighted_at pos row B x N).eqSymm (one_mul _) (one_mul _)
      (bounded_product _ _ _ _ _ _ (le_refl one) hD scalar simpler)

theorem bounds (s : Option Bool) (q o c K p a b u v den B rate : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ho : Γ ⊢[PRAAx] lt o (count q))
    (hc : Γ ⊢[PRAAx] le (num 552) c) (hp : Γ ⊢[PRAAx] le (num 7) p) (hb : Γ ⊢[PRAAx] le one b)
    (hg : Γ ⊢[PRAAx] gap rate a b) (hd : Γ ⊢[PRAAx] le one den) :
    let x := data q o c K p a b u v den
    Γ ⊢[PRAAx] rows (shiftBody (factor s)) (pairT B x) rate two := by
  refine .allI (.allI (.impI ?_))
  let lift (z : PTm n) := Syn.shift (Syn.shift z)
  let t : PTm (n+2) := var (Fin.succ (0 : Fin (n+1)))
  let i : PTm (n+2) := var 0
  let Δ := le (cutoff (lift rate) t) (succ i) :: (Γ.map Fm.shift).map Fm.shift
  have live : Δ ⊢[PRAAx] lt (lift o) (count (lift q)) := by
    simpa only [lift,Syn.shift,subst_count] using (Order.shift_lt (Order.shift_lt ho)).wk
  have char : Δ ⊢[PRAAx] le (num 552) (lift c) := by
    simpa only [lift,Syn.shift,PTm.subst_num] using (Order.shift_le (Order.shift_le hc)).wk
  have phase : Δ ⊢[PRAAx] le (num 7) (lift p) := by
    simpa only [lift,Syn.shift,PTm.subst_num] using (Order.shift_le (Order.shift_le hp)).wk
  have margin : Δ ⊢[PRAAx] gap (lift rate) (lift a) (lift b) := by
    simpa only [lift,Fm.shift,Syn.shift,subst_gap] using hg.shift.shift.wk
  have actual := point s (lift q) (lift o) (lift c) (lift K) (lift p) (lift a) (lift b) (lift u)
    (lift v) (lift den) (lift B) (succ i) t (lift rate) (Order.shift_one_le (Order.shift_one_le hq)).wk
    live char phase (Order.shift_one_le (Order.shift_one_le hb)).wk margin (Order.shift_one_le (Order.shift_one_le hd)).wk
    (Prf.hyp0 : Δ ⊢[PRAAx] _)
  simpa only [i,t,Δ,lift,Syn.shift,inst2_shiftBody,subst_pairT,subst_data,subst_cutoff,subst_unit,
    Syn.subst_var,two,one,PTm.subst_zero,PTm.subst_succ] using actual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedWeightedDyadicRows
