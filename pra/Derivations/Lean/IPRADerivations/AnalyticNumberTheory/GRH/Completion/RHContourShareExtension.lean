import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourPrefixExtension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRowBound

/-! Share a longer real window with the signed Mellin polynomial.
Only the two factorial horizons change. Their values need only
cover the original prefix for the short-window comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 510000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourShareExtension

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit_positive)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalHorner (canonical qadd)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open PrimeRemainderDyadicCutoffBound (dyadic_mesh_factor)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen meshScale integerCutoff)
open PrimeRemainderMellinDirichletPrefix (panels)
open RHContourMellinSlacks (slacks)
open RHContourMellinWindow (weight logNode data subst_weight subst_data subst_nodeDen)
open RHContourPrefixExtension (covered prefix_eq log_eq)
open GaussianRealMagnitude (magnitude)
open RHContourRealShares (read shares)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open WindowBridgeSum (prefix_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g : Grid) (X H : PTm 1)

def extend : Grid := { g with source := RHContourPrefixExtension.replace g.source X H }

def ready (x T : PTm n) : Fm PTm n :=
  le one T ⋏ scalarAt g.offset x ≐ zero ⋏
  le (scalarAt g.gridClock x) (scalarAt g.logClock x) ⋏
  scalarAt g.source.mesh x ≐ GammaEulerConstantName.mesh (scalarAt g.logClock x) ⋏
  le T (scalarAt g.source.cutoff x) ⋏ le T (scalarAt X x) ⋏
  le (scalarAt g.source.mesh x*succ T) (scalarAt g.source.horizon x) ⋏
  le (scalarAt g.source.mesh x*succ T) (scalarAt H x)

ipra_subst ready [subst_scalarAt,GammaEulerConstantName.mesh]

theorem agree (i x T : PTm n) (h : Γ ⊢[PRAAx] ready g X H x T)
    (hi : Γ ⊢[PRAAx] lt i (panels g T x)) :
    Γ ⊢[PRAAx] covered g.source X H x (integerCutoff g i x) (scalarAt g.logClock x) ⋏
      logNode g i x ≐ logNode (extend g X H) i x := by
  unfold ready at h
  ipra_rcases h as ⟨hT,offset,hv,hm,hc,hX,hh,hH⟩
  let a := nodeNum g i x
  let b := nodeDen g x
  let s := meshScale g x
  let M := scalarAt g.source.mesh x
  have ha : Γ ⊢[PRAAx] le b a := le_add_right _ _
  have hb : Γ ⊢[PRAAx] le one b := unit_positive _
  have last := RHContourRowBound.before g i T x hT offset hi
  have hk : Γ ⊢[PRAAx] le (integerCutoff g i x) T :=
    Division.quo_lt_of_lt_mul (Common.pos_of_one_le hb) (le_congr (.eqRefl _) (mul_comm T b) last)
  have prime := le_congr (congrMul hm (.eqRefl _)) (.eqRefl _)
    (mul_le_mul_left M (le_trans hk (le_succ_self _)))
  have scale : Γ ⊢[PRAAx] M ≐ b*s := hm.eqTrans (dyadic_mesh_factor _ _ hv).andE₂
  have log : Γ ⊢[PRAAx] le (s*(a+b)) (M*succ T) :=
    le_congr (.eqRefl _) ((show Γ ⊢[PRAAx] s*(T*b+b) ≐ b*s*succ T by ipra_ring).eqTrans
      (congrMul scale.eqSymm (.eqRefl _))) (mul_le_mul_left s (add_le_add_right b (le_of_lt last)))
  exact .andI (.andI hm (.andI (le_trans hk hc) (.andI (le_trans hk hX)
    (.andI (le_trans prime hh) (le_trans prime hH)))))
    (log_eq a b s _ _ ha (le_trans log hh) (le_trans log hH))

theorem weight_eq (i x T p C E K κ f : PTm n) (h : Γ ⊢[PRAAx] ready g X H x T)
    (hi : Γ ⊢[PRAAx] lt i (panels g T x)) :
    Γ ⊢[PRAAx] weight g i x p C E K κ f ≐ weight (extend g X H) i x p C E K κ f := by
  have hb : Γ ⊢[PRAAx] le one (nodeDen g x) := unit_positive _
  have ha := le_trans hb (le_add_right _ (scalarAt g.offset x+i))
  have a := agree g X H i x T h hi
  unfold weight
  rw [prefix_body_at,prefix_body_at]
  exact qsub_congr (qmul_congr (.eqRefl _) (qadd_congr
    (qadd_congr (.eqRefl _) (qmul_congr (.eqRefl _) a.andE₂)) (.eqRefl _)))
    (prefix_eq g.source X H _ _ _ _ _ a.andE₁ ha hb)

private theorem magnitude_congr {w v : PTm n} (h : Γ ⊢[PRAAx] w ≐ v) :
    Γ ⊢[PRAAx] magnitude w ≐ magnitude v := by ipra_rw [h]

theorem shares_eq (i x T p C E K κ f : PTm n) (h : Γ ⊢[PRAAx] ready g X H x T)
    (hi : Γ ⊢[PRAAx] lt i (panels g T x)) :
    Γ ⊢[PRAAx] inst2 (shares g) i (data x p C E K κ f) ≐
      inst2 (shares (extend g X H)) i (data x p C E K κ f) :=
  (read g i x p C E K κ f).eqTrans
    ((magnitude_congr (weight_eq g X H i x T p C E K κ f h hi)).eqTrans
      (read (extend g X H) i x p C E K κ f).eqSymm)

private theorem transport (r s w W b : PTm n) (e : Γ ⊢[PRAAx] r ≐ s)
    (h : Γ ⊢[PRAAx] positive r ⋏ canonical r ⋏ bounded r W b ⋏ positive (qsub r w) ⋏ positive (qadd r w)) :
    Γ ⊢[PRAAx] positive s ⋏ canonical s ⋏ bounded s W b ⋏ positive (qsub s w) ⋏ positive (qadd s w) := by
  ipra_rw [e] at h
  exact h

theorem slacks_extended (x T p C E K κ f W : PTm n) (h : Γ ⊢[PRAAx] ready g X H x T)
    (small : Γ ⊢[PRAAx] slacks g (shares g) (panels g T x) x p C E K κ f W (data x p C E K κ f)) :
    Γ ⊢[PRAAx] slacks g (shares (extend g X H)) (panels g T x) x p C E K κ f W (data x p C E K κ f) := by
  unfold slacks
  ipra_enter [hi] with [h,small] using [panels,subst_data,subst_nodeDen]
  ipra_scope i sh Δ shifting [x,T,p,C,E,K,κ,f]
  ipra_specialize small at i as row with [hi] using [slacks,subst_weight,subst_data,subst_nodeDen]
  exact transport _ _ _ _ _ (shares_eq g X H i x' T' p' C' E' K' κ' f' h hi)
    row

#print axioms weight_eq
#print axioms shares_eq
#print axioms slacks_extended

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourShareExtension
