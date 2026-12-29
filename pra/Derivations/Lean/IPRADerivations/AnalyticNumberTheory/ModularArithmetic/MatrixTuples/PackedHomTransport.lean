import IPRADerivations.Core.Chain
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomSimilarity
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHomDual

/-! # Changing both coordinates of a rectangular intertwiner count

The inverse identities and one intertwining equation per pair suffice.
Multiplication by a unit first puts arbitrary input words in range.
Transposing exchanges the two actions without requiring a prime modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 14500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {P b c t u L Q L' Q' W T W' T' : PTm n}

/-- Left and right multiplication by a unit agree even on words outside the rectangle. -/
theorem mul_unit_eq_unit_mul (m k A : PTm n) (hp : Γ ⊢[PRAAx] le two P) :
    Γ ⊢[PRAAx] mul P m k k A (unit P k) ≐ mul P m m k (unit P m) A := by
  have h := le_trans Common.one_le_two hp
  exact ipra_chain [← unit_mul hp (mul_lt m k k A (unit P k) h),
    ← mul_assoc m m k k (unit P m) A (unit P k) h,
    mul_unit hp (mul_lt m m k (unit P m) A h)]

theorem rectangular_inverse_intertwines (hp : Γ ⊢[PRAAx] le two P)
    (ll : Γ ⊢[PRAAx] mul P b c b L' L ≐ unit P b)
    (ll' : Γ ⊢[PRAAx] mul P c b c L L' ≐ unit P c)
    (lw : Γ ⊢[PRAAx] mul P c b b L W ≐ mul P c c b W' L) :
    Γ ⊢[PRAAx] mul P b b c W L' ≐ mul P b c c L' W' :=
  factor_intertwines hp ll lw.eqSymm (mul_unit_eq_unit_mul c c W' hp) ll'

private theorem trim_left (m k d A B : PTm n) (hp : Γ ⊢[PRAAx] le two P) :
    Γ ⊢[PRAAx] mul P m k d (mul P m m k (unit P m) A) B ≐ mul P m k d A B := by
  have h := le_trans Common.one_le_two hp
  exact (mul_assoc m m k d (unit P m) A B h).eqTrans (unit_mul hp (mul_lt m k d A B h))

private theorem trim_right (m k d A B : PTm n) (hp : Γ ⊢[PRAAx] le two P) :
    Γ ⊢[PRAAx] mul P m k d A (mul P k k d (unit P k) B) ≐ mul P m k d A B := by
  have h := le_trans Common.one_le_two hp
  exact ipra_chain [mul_eq P m k d (.eqRefl A) (mul_unit_eq_unit_mul k d B hp).eqSymm,
    ← mul_assoc m k d d A B (unit P d) h,mul_unit hp (mul_lt m k d A B h)]

theorem homCount_transport_left (t T : PTm n) (hp : Γ ⊢[PRAAx] le two P)
    (ll : Γ ⊢[PRAAx] mul P b c b L' L ≐ unit P b)
    (ll' : Γ ⊢[PRAAx] mul P c b c L L' ≐ unit P c)
    (lw : Γ ⊢[PRAAx] mul P c b b L W ≐ mul P c c b W' L) :
    Γ ⊢[PRAAx] homCount P b t W T ≐ homCount P c t W' T := by
  have h := le_trans Common.one_le_two hp
  have wl := rectangular_inverse_intertwines hp ll ll' lw
  refine homCount_similarity t T hp (mul_lt c c b (unit P c) L h)
    (mul_lt b b c (unit P b) L' h) ?_ ?_ ?_ ?_
  · exact ipra_chain [trim_left b c b L' _ hp,trim_right b c b L' L hp,ll]
  · exact ipra_chain [trim_left c b c L _ hp,trim_right c b c L L' hp,ll']
  · exact ipra_chain [trim_right c c b W' L hp,← lw,← trim_left c b b L W hp]
  · exact ipra_chain [trim_right b b c W L' hp,wl,← trim_left b c c L' W' hp]

theorem homCount_transport_right (b W : PTm n) (hp : Γ ⊢[PRAAx] le two P)
    (qq : Γ ⊢[PRAAx] mul P t u t Q Q' ≐ unit P t)
    (qq' : Γ ⊢[PRAAx] mul P u t u Q' Q ≐ unit P u)
    (tq : Γ ⊢[PRAAx] mul P t t u T Q ≐ mul P t u u Q T') :
    Γ ⊢[PRAAx] homCount P b t W T ≐ homCount P b u W T' := by
  have h := le_trans Common.one_le_two hp
  have a := (transpose_mul t u t Q Q' h).eqSymm.eqTrans
    ((transpose_eq P t t qq).eqTrans (transpose_unit t hp))
  have a' := (transpose_mul u t u Q' Q h).eqSymm.eqTrans
    ((transpose_eq P u u qq').eqTrans (transpose_unit u hp))
  have e := (transpose_mul t t u T Q h).eqSymm.eqTrans
    ((transpose_eq P t u tq).eqTrans (transpose_mul t u u Q T' h))
  exact ipra_chain [homCount_dual b t W T h,
    homCount_transport_left b (transpose P b b W) hp a a' e,← homCount_dual b u W T' h]

theorem homCount_transport (hp : Γ ⊢[PRAAx] le two P)
    (ll : Γ ⊢[PRAAx] mul P b c b L' L ≐ unit P b)
    (ll' : Γ ⊢[PRAAx] mul P c b c L L' ≐ unit P c)
    (qq : Γ ⊢[PRAAx] mul P t u t Q Q' ≐ unit P t)
    (qq' : Γ ⊢[PRAAx] mul P u t u Q' Q ≐ unit P u)
    (lw : Γ ⊢[PRAAx] mul P c b b L W ≐ mul P c c b W' L)
    (tq : Γ ⊢[PRAAx] mul P t t u T Q ≐ mul P t u u Q T') :
    Γ ⊢[PRAAx] homCount P b t W T ≐ homCount P c u W' T' :=
  (homCount_transport_left t T hp ll ll' lw).eqTrans (homCount_transport_right c W' hp qq qq' tq)

#print axioms mul_unit_eq_unit_mul
#print axioms rectangular_inverse_intertwines
#print axioms homCount_transport_left
#print axioms homCount_transport_right
#print axioms homCount_transport

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
