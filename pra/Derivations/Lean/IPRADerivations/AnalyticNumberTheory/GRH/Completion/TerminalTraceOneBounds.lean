import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceOne
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateObservations

/-! The mixed trace check for a unit packet is already paid by
the pure trace check, at the identical precision. Every target
has norm at most one. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceOne

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_one)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (qone_bounded bound_congr bounded_product_one_left)
open RationalGaussianEmbedding (embed_congr)
open RationalIntegerNormalization (normalize_integer)
open TerminalGeneratorHankel (close images)
open TerminalGeneratorMixed (mixed image)
open TerminalGeneratorMultiplier (caps)
open TerminalGeneratorProjection (target source)
open TerminalTraceClock (observed)
open TerminalTraceGenerator (powers traces)
open TerminalTraceRecovery (signed trace)
open private unit_scale from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceOne

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem observation (A m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] observed (traces A (packet m) m) i ≐
      RationalGaussianEmbedding.embed (trace (powers A m) i) := by
  apply embed_congr
  apply normalize_integer _ _ _ (le_refl one)
  unfold signed
  ipra_rw [sample A m i hi] using [ZT.subst_eq,ZT.subst_mul,ZT.subst_ofNat]
  exact unit_scale (signed (powers A m) i)

theorem mixed_of_close (A m D : PTm n) (h : Γ ⊢[PRAAx] close A m D) :
    Γ ⊢[PRAAx] mixed A (packet m) m D := by
  unfold mixed
  ipra_enter [hi]
  ipra_scope i sh Δ shifting [A,m]
  have e := h.allOpen.wk.impE (lt_of_lt_of_le hi (le_add_right _ _))
  exact distance_congr (sums A' m' i).eqSymm (observation A' m' i hi).eqSymm
    (.eqRefl _) (.eqRefl _) e

theorem image_bound (m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] bounded (target (packet m) m i) one one := by
  have hd := le_congr (.eqRefl one) (denominator m).eqSymm (le_refl one (Γ := Γ))
  have hu := TerminalGeneratorMixed.unit _ hd
  have hv := bound_congr (at_label m i hi).eqSymm (.eqRefl _) (.eqRefl _) qone_bounded
  have e := bounded_product_one_left (le_refl one) hu hv
  exact bound_congr (image (packet m) m i hi).eqSymm (one_mul one) (.eqRefl _) e

theorem packet_caps (m U V : PTm n) (hv : Γ ⊢[PRAAx] le one V)
    (h : Γ ⊢[PRAAx] le V U) : Γ ⊢[PRAAx] caps (packet m) m U V := by
  unfold caps
  ipra_enter [hi] with [hv,h]
  exact bounded_radius_mono _ _ _ _ _ (le_refl one) hv
    (le_congr (one_mul _).eqSymm (Common.mul_one_right _).eqSymm h) (image_bound _ _ hi)

theorem packet_source (A m D H : PTm n) (hh : Γ ⊢[PRAAx] le one H)
    (h : Γ ⊢[PRAAx] close A m D) : Γ ⊢[PRAAx] source A m D H (packet m) := by
  refine .andI (le_congr (.eqRefl _) (denominator m).eqSymm (le_refl one))
    (.andI ?_ (mixed_of_close A m D h))
  unfold images
  ipra_enter [hi] with [hh]
  exact bounded_radius_mono_one hh (image_bound _ _ hi)

theorem multiplier (A m D : PTm 1) (v : TerminalGeneratorCaps.Radius) {Δ : List (Fm PTm 1)}
    (hh : Δ ⊢[PRAAx] le one v.height) (hd : Δ ⊢[PRAAx] le one v.den)
    (h : Δ ⊢[PRAAx] le v.den v.num) (c : Δ ⊢[PRAAx] close A m D) :
    Δ ⊢[PRAAx] TerminalRateObservations.multiplier A (packet m) m D v :=
  .andI (packet_source _ _ _ _ hh c) (packet_caps _ _ _ hd h)

#print axioms mixed_of_close
#print axioms multiplier

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceOne
