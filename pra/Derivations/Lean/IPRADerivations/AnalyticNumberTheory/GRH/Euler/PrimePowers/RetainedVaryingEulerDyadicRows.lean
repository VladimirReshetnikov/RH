import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerCutoff
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.GaussianDyadicRowTail

/-! Dyadic decay of the literal varying Euler and Dirichlet rows for
the rectangular product comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerDyadicRows

open_ipra
open LeanProofs.IPRA (shiftBody inst2_shiftBody)
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono_den bounded_radius_mono_same)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open RetainedPrimePowerEulerLine (source subst_source)
open RetainedVaryingEulerCutoff (data subst_data dirichletBody eulerBody dirichlet_body_at euler_body_at)
open RetainedVaryingEulerCoefficient (eulerTerm)
open RetainedPrimePowerConvolution (log_weight_bound)
open RawCharacterFractionalLogWeight (stride subst_stride weighted_factor_bound)
open GaussianDyadicRowTail (rows cutoff subst_cutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem bit_length_bound (N S : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hS : Γ ⊢[PRAAx] le one S) :
    let B := binaryLength N
    let j := quo (pred B) S
    Γ ⊢[PRAAx] le (cutoff S j) N ⋏ le B (S*succ j) := by
  let B := binaryLength N
  let j := quo (pred B) S
  have hPos := Common.pos_of_one_le hS
  have lower := unit_monotone (Division.quo_mul_le (x := pred B) hPos)
  have upper := Division.lt_mul_succ_quo (x := pred B) hPos
  refine .orE (zero_or_succ B) ?_ ?_
  · let Δ := (B ≐ zero) :: Γ
    have read : Δ ⊢[PRAAx] pred B ≐ zero := by
      have e : Δ ⊢[PRAAx] pred B ≐ pred (zero : PTm n) := by
        ipra_congr (pred (var 0) : PTm 1) with [Prf.hyp0]
      exact e.eqTrans pred_zero
    have U : Δ ⊢[PRAAx] unit (pred B) ≐ one :=
      (congrAp2 powF read (.eqRefl _)).eqTrans (pw_zero two)
    exact .andI (le_trans lower.wk (le_congr U.eqSymm (.eqRefl _) hN.wk))
      (le_congr Prf.hyp0.eqSymm (.eqRefl _) (zero_le _))
  · let Δ := (B ≐ succ (pred B)) :: Γ
    have exactB : Δ ⊢[PRAAx] B ≐ succ (pred B) := Prf.hyp0
    have prev : Δ ⊢[PRAAx] lt (pred B) B := le_congr (.eqRefl _) exactB.eqSymm (le_refl _)
    have hPrev : Δ ⊢[PRAAx] le (unit (pred B)) N :=
      .orE (le_total (unit (pred B)) N) Prf.hyp0
        (.botE _ (.impE (binary_length_minimal N (pred B) prev.wk) Prf.hyp0))
    exact .andI (le_trans lower.wk hPrev)
      (le_congr exactB.eqSymm (.eqRefl _) upper.wk)

private theorem row_point (logarithmic : Bool) (q o c l K p a b u v den N r : PTm n)
    (hs : Γ ⊢[PRAAx] source q o c p den) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hN : Γ ⊢[PRAAx] le (cutoff (stride one b) r) N) :
    Γ ⊢[PRAAx] bounded (inst2 (if logarithmic then eulerBody else dirichletBody) N (data q o c l K p a b u v den))
      (stride one b*num 17) (N*unit r) := by
  let S := stride one b
  let C := S*num 17
  let B := binaryLength N
  have hS : Γ ⊢[PRAAx] le one S := positive_product _ _ Common.one_le_two hb
  have hP : Γ ⊢[PRAAx] le one N := le_trans (unit_positive _) hN
  have hU : Γ ⊢[PRAAx] le one (N*unit r) := positive_product _ _ hP (unit_positive r)
  have h16 : Γ ⊢[PRAAx] le one (num 16) := Common.one_le_succ (num 15)
  cases logarithmic with
  | false =>
    have hbS : Γ ⊢[PRAAx] le b S :=
      le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right b Common.one_le_two)
    have n0 := le_trans (unit_monotone (mul_le_mul_left r hbS)) hN
    have raw := RawCharacterRightStripTail.fraction_factor_bound q o c K p N a b u v den r
      (Common.pos_of_one_le hs.andE₁) hs.andE₂.andE₁ hs.andE₂.andE₂.andE₁ hs.andE₂.andE₂.andE₂.andE₁
      hb ha n0 hs.andE₂.andE₂.andE₂.andE₂
    have radius := bounded_radius_mono_den hU
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (N*unit r) h16)) raw
    exact bound_congr (dirichlet_body_at q o c l K p a b u v den N).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono_same hU (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (num 17) hS)) radius)
  | true =>
    have pay {Δ : List (Fm PTm n)} (src : Δ ⊢[PRAAx] source q o c p den)
        (bPos : Δ ⊢[PRAAx] le one b) (aPos : Δ ⊢[PRAAx] lt b a)
        (r' : PTm n) (order : Δ ⊢[PRAAx] le r r')
        (height : Δ ⊢[PRAAx] le (cutoff S r') N) (width : Δ ⊢[PRAAx] le B (S*succ r')) :
        Δ ⊢[PRAAx] bounded (inst2 eulerBody N (data q o c l K p a b u v den)) C (N*unit r) := by
      have lb := log_weight_bound (Γ := Δ) l N B (binary_length_correct N).andE₁
      have cap := bound_congr (.eqRefl _) (pw_one B).eqSymm (.eqRefl _) lb
      have near := weighted_factor_bound (RetainedEulerWeightedProduct.logWeight l N) q o c K p N a b u v den
        B one r' src.andE₁ src.andE₂.andE₁ src.andE₂.andE₂.andE₁ src.andE₂.andE₂.andE₂.andE₁
        bPos aPos src.andE₂.andE₂.andE₂.andE₂ height width cap
      have smaller : Δ ⊢[PRAAx] le (N*unit r) (num 16*(N*unit r')) :=
        le_trans (mul_le_mul_left N (unit_monotone order))
          (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (N*unit r') (Common.one_le_succ (num 15))))
      have read := euler_body_at (Γ := Δ) q o c l K p a b u v den N
      exact bound_congr read.eqSymm (congrMul (pw_one S) (.eqRefl _)) (.eqRefl _)
        (bounded_radius_mono_den (positive_product _ _ (le_trans (unit_positive _) height) (unit_positive r))
          smaller near)
    let j := quo (pred B) S
    have cover := bit_length_bound N S hP hS
    refine .orE (le_total j r) ?_ ?_
    · exact pay hs.wk hb.wk ha.wk r (le_refl _) hN.wk
        (le_trans cover.andE₂.wk (mul_le_mul_left S (Order.succ_le_succ Prf.hyp0)))
    · exact pay hs.wk hb.wk ha.wk j Prf.hyp0 cover.andE₁.wk cover.andE₂.wk

/-- The two original finite rows obey the same lower-cutoff profile,
even with the logarithm in the literal prime-power row. -/
theorem dyadic_rows (logarithmic : Bool) (q o c l K p a b u v den : PTm n)
    (hs : Γ ⊢[PRAAx] source q o c p den) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] rows (shiftBody (if logarithmic then eulerBody else dirichletBody))
      (data q o c l K p a b u v den) (stride one b) (stride one b*num 17) := by
  refine .allI (.allI (.impI ?_))
  let sh (z : PTm n) := Syn.shift (Syn.shift z)
  let r : PTm (n+2) := var (Fin.succ (0 : Fin (n+1)))
  let i : PTm (n+2) := var 0
  let Δ := le (cutoff (stride one (sh b)) r) (succ i) :: (Γ.map Fm.shift).map Fm.shift
  have src : Δ ⊢[PRAAx] source (sh q) (sh o) (sh c) (sh p) (sh den) := by
    simpa only [sh,Syn.shift,Fm.shift,subst_source] using hs.shift.shift.wk
  have point := row_point logarithmic (sh q) (sh o) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b) (sh u)
    (sh v) (sh den) (succ i) r src (Order.shift_one_le (Order.shift_one_le hb)).wk
    (Order.shift_lt (Order.shift_lt ha)).wk (Prf.hyp0 : Δ ⊢[PRAAx] _)
  simpa only [i,r,Δ,sh,Syn.shift,inst2_shiftBody,subst_data,subst_stride,subst_cutoff,subst_unit,
    Syn.subst_var,one,PTm.subst_zero,PTm.subst_succ,PTm.subst_mul,PTm.subst_num] using point

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerDyadicRows
