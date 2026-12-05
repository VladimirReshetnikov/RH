import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.GaussianDyadicRowTail
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterDyadicRate
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.GaussianMobiusHyperbola
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.PrincipalSampledReciprocal
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCommonRowError

/-! Absolute tails for the actual principal Dirichlet head and both signs of its
Möbius inverse. A gap of at least 1/R above real part one gives dyadic rate R
uniformly in the height, the modulus, and the representation of the real part. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalWeightedDyadicRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono bounded_radius_mono_same bounded_radius_mono_one)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalHorner (positive_product)
open GaussianRationalReciprocal (bounded_product_one_left bound_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum sum_congr_bounded)
open GaussianRationalDistanceOrder (distance_congr)
open PrincipalSampledReciprocal (row data subst_data row_at)
open GaussianMobiusHyperbola (plain weighted plain_at weighted_at)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianDyadicRowTail (cutoff subst_cutoff rows finite_tail)
open RawCharacterDyadicRate (gap subst_gap weight)
open PrincipalTaylorCommonHead (unitSample unitTable subst_unitTable unit_table_at)
open CorrectedCharacterScheduledTail (tableData subst_tableData body_at)
open PrincipalTaylorCommonRowError (rawHead)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The unweighted prefix and the positive and negative Möbius factors all
use exactly the same retained principal sampler. -/
def factor : Option Bool → PTm 2
  | none => plain row
  | some pos => weighted pos row

private theorem point (s : Option Bool) (q K p a b u v den B N r rate : PTm n)
    (hp : Γ ⊢[PRAAx] le (num 7) p) (hb : Γ ⊢[PRAAx] le one b)
    (hg : Γ ⊢[PRAAx] gap rate a b) (hd : Γ ⊢[PRAAx] le one den)
    (hN : Γ ⊢[PRAAx] le (cutoff rate r) N) :
    let x := data q K p a b u v den
    Γ ⊢[PRAAx] bounded (inst2 (factor s) N (pairT B x)) two (N*unit r) := by
  let x := data q K p a b u v den
  let D := N*unit r
  have hn := le_trans (unit_positive (r*rate)) hN
  have hD := positive_product _ _ hn (unit_positive r)
  have h64 : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
  have wd := RawCharacterRightStripTail.weighted_phase_of_weight D K p N a b u v den
    hp hn hD (weight r rate K a b N hb hg hN) hd
  have phase := bounded_radius_mono _ _ _ two D (positive_product _ _ hD h64) hD
    (le_congr (.eqRefl _) (by dsimp [D]; ipra_ring) (mul_le_mul_right D
      (le_of_eq_add (d := num 63) (by ipra_ring) : Γ ⊢[PRAAx] le (num 65) (two*num 64)))) wd
  have chi : Γ ⊢[PRAAx] bounded (unitSample q N) one one :=
    bounded_radius_mono_one (Common.eqb_le_one _ _) (radius_bounded _ _ (le_refl one))
  have simpler := bound_congr (row_at q K p a b u v den N).eqSymm (one_mul two) (.eqRefl _)
    (bounded_product_one_left hD chi phase)
  cases s with
  | none => exact bound_congr (plain_at row B x N).eqSymm (.eqRefl _) (.eqRefl _) simpler
  | some pos =>
    have bit : Γ ⊢[PRAAx] le (GaussianMobiusReciprocal.part pos B N) one := by
      cases pos
      · exact le_trans (le_add_left _ _) (Mobius.mu_parts_le_one B N)
      · exact le_trans (le_add_right _ _) (Mobius.mu_parts_le_one B N)
    have scalar := bounded_radius_mono_same (le_refl one) bit
      (radius_bounded (Γ := Γ) (GaussianMobiusReciprocal.part pos B N) one (le_refl one))
    exact bound_congr (weighted_at pos row B x N).eqSymm (one_mul _) (.eqRefl _)
      (bounded_product_one_left hD scalar simpler)

theorem bounds (s : Option Bool) (q K p a b u v den B rate : PTm n)
    (hp : Γ ⊢[PRAAx] le (num 7) p) (hb : Γ ⊢[PRAAx] le one b)
    (hg : Γ ⊢[PRAAx] gap rate a b) (hd : Γ ⊢[PRAAx] le one den) :
    let x := data q K p a b u v den
    Γ ⊢[PRAAx] rows (shiftBody (factor s)) (pairT B x) rate two := by
  refine .allI (.allI (.impI ?_))
  let lift (z : PTm n) := Syn.shift (Syn.shift z)
  let t : PTm (n+2) := var (Fin.succ 0)
  let i : PTm (n+2) := var 0
  let Δ := le (cutoff (lift rate) t) (succ i) :: (Γ.map Fm.shift).map Fm.shift
  have phase : Δ ⊢[PRAAx] le (num 7) (lift p) := by
    simpa only [lift,Syn.shift,PTm.subst_num] using (Order.shift_le (Order.shift_le hp)).wk
  have margin : Δ ⊢[PRAAx] gap (lift rate) (lift a) (lift b) := by
    simpa only [lift,Fm.shift,Syn.shift,subst_gap] using hg.shift.shift.wk
  have actual := point s (lift q) (lift K) (lift p) (lift a) (lift b) (lift u)
    (lift v) (lift den) (lift B) (succ i) t (lift rate) phase
    (Order.shift_one_le (Order.shift_one_le hb)).wk margin (Order.shift_one_le (Order.shift_one_le hd)).wk
    (Prf.hyp0 : Δ ⊢[PRAAx] _)
  simpa only [i,t,Δ,lift,Syn.shift,inst2_shiftBody,subst_pairT,subst_data,subst_cutoff,subst_unit,
    Syn.subst_var,two,one,PTm.subst_zero,PTm.subst_succ] using actual

/-- Reading back the unweighted factor returns the original raw principal head. -/
theorem raw_prefix (q K p a b u v den B M : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] sum (shiftBody (factor none)) M (pairT B (data q K p a b u v den)) ≐
      rawHead M q K p a b u v den := by
  unfold rawHead
  refine GaussianRationalFiniteSum.sum_congr_bounded (shiftBody (factor none)) CorrectedCharacterWeightedTail.body M _ _ ?_
  refine .allI (.impI ?_)
  let sh (z : PTm n) := Syn.shift z
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh M) :: Γ.map Fm.shift
  let x := data (sh q) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den)
  have left := (plain_at (Γ := Δ) row (sh B) x (succ i)).eqTrans
    (row_at (sh q) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) (succ i))
  have right := (body_at (Γ := Δ) (unitTable (sh q)) (sh q) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) i).eqTrans
    (qmul_congr (unit_table_at _ _ (Common.pos_of_one_le (Order.shift_one_le hq).wk)) (.eqRefl _))
  simpa only [factor,sh,Δ,i,x,Syn.shift,inst2_shiftBody,subst_pairT,subst_data,subst_unitTable,subst_tableData]
    using left.eqTrans right.eqSymm

/-- For every later finite stage the literal principal raw head stays within
4·2^R/2^t of its value at index 2^(Rt), throughout the strip σ≥1+1/R. -/
theorem raw_tail (q K p a b u v den rate M t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le (num 7) p) (hb : Γ ⊢[PRAAx] le one b)
    (hg : Γ ⊢[PRAAx] gap rate a b) (hd : Γ ⊢[PRAAx] le one den)
    (hr : Γ ⊢[PRAAx] le one rate) (hm : Γ ⊢[PRAAx] le (cutoff rate t) M) :
    Γ ⊢[PRAAx] distanceBounded (rawHead M q K p a b u v den) (rawHead (cutoff rate t) q K p a b u v den)
      (two*(two*unit rate)) (unit t) :=
  distance_congr (raw_prefix q K p a b u v den zero M hq) (raw_prefix q K p a b u v den zero (cutoff rate t) hq)
    (.eqRefl _) (.eqRefl _) (finite_tail _ _ rate two M t hr (bounds none q K p a b u v den zero rate hp hb hg hd) hm)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalWeightedDyadicRows
