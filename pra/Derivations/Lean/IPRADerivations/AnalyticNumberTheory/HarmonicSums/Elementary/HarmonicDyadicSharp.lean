import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.Harmonic
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderCertificates
import IPRADerivations.Core.SubstCommand

/-! # A dyadic harmonic bound below three quarters

For each j from 1 to K, the quadratic 4K² − 3Kj + j² bounds
4K³/(K+j) from above. The difference after multiplication by K+j
is j(K−j)². A cubic whose increments dominate six times this
quadratic has value 17K³ at K. The argument works for every mesh F,
without divisibility conditions on F. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper

open_ipra
open Harmonic (S hB S_at_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def cubicBound (K F i : PTm n) := le
  (num 24*(K*K*K)*S (K+i) F + num 9*K*i*i*F)
  (num 24*(K*K*K)*S K F + (num 24*K*K*i + two*i*i*i)*F)

ipra_subst cubicBound [S,subst_ap2]

private theorem cubic_step (K F i : PTm n) (ih : Γ ⊢[PRAAx] cubicBound K F i)
    (hi : Γ ⊢[PRAAx] lt i K) : Γ ⊢[PRAAx] cubicBound K F (succ i) := by
  have next : Γ ⊢[PRAAx] S (K+succ i) F ≐ S (K+i) F + quo F (succ (K+i)) :=
    (congrAp2 (sumF hB) (add_succ K i) (.eqRefl F)).eqTrans (S_at_succ _ _)
  have div := Division.mul_quo_le (Γ := Γ) (x := F) (.eqRefl (succ (K+i)))
  -- For j = i+1 the extra increment is 3K + 6(K−j) + 2.
  unfold cubicBound at ih ⊢
  ipra_le sl ih + 6*(𝔞 (K*K+succ i*succ i) + 3*𝔞 K*sl hi)*sl div +
    6*𝔞 (succ i*quo F (succ (K+i)))*sl hi*sl hi +
    𝔞 F*(3*𝔞 K + 6*sl hi + 2) with -24*𝔞 (K*K*K)*natEq next

private theorem cubic_block (K F : PTm n) : Γ ⊢[PRAAx] cubicBound K F K := by
  ipra_qfind_upto K with (cubicBound (Syn.shift K) (Syn.shift F) (var 0))
    (le_QF _ _) [subst_cubicBound]
  · have base := congrAp2 (Γ := Γ) (sumF hB) (add_zero K) (.eqRefl F)
    unfold cubicBound
    ipra_le 0 with -24*𝔞 (K*K*K)*natEq base
  · ipra_step [ih,hi] using [subst_cubicBound]
    exact cubic_step _ _ _ ih hi

/-- A single doubling adds at most 17/24 of the mesh. -/
theorem sharp_double_upper (K F : PTm n) :
    Γ ⊢[PRAAx] le (num 24*S (K+K) F) (num 24*S K F+num 17*F) := by
  ipra_cases (zero_or_succ K) as [hz,pos]
  · have eq := congrAp2 (sumF hB) ((congrAdd (.eqRefl K) hz).eqTrans (add_zero K)) (.eqRefl F)
    ipra_le 17*𝔞 F with -24*natEq eq
  · have hk := Common.one_le_of_pos pos
    apply Common.mul_cancel_le (Common.one_le_mul _ _ (Common.one_le_mul _ _ hk hk) hk)
    ipra_le sl (cubic_block K F)

/-- Sum the same bound over d consecutive dyadic intervals starting at B. -/
theorem sharp_scaled_dyadic (B F d : PTm n) :
    Γ ⊢[PRAAx] le (num 24*S (B*pw two d) F) (num 24*S B F+num 17*d*F) := by
  ipra_induct d (le_QF _ _) using [S,pw,subst_ap2]
  · have eq : Γ ⊢[PRAAx] B*pw two zero ≐ B := by
      ipra_lc 𝔞 B*natEq (pw_zero (two : PTm n))
    ipra_le 0 with -24*natEq (congrAp2 (sumF hB) eq (.eqRefl F))
  · ipra_step [ih] using [S,pw,subst_ap2]
    ipra_scope i sh Δ shifting [B,F]
    let K := B'*pw two i
    have eq : Δ ⊢[PRAAx] B'*pw two (succ i) ≐ K+K := by
      ipra_lc [K] 𝔞 B'*natEq (pw_succ (Γ := Δ) two i)
    have step := sharp_double_upper (Γ := Δ) K F'
    have same := congrMul (.eqRefl (num 24)) (congrAp2 (sumF hB) eq (.eqRefl F'))
    have cost : Δ ⊢[PRAAx] (num 24*S B' F'+num 17*i*F')+num 17*F' ≐
        num 24*S B' F'+num 17*succ i*F' := by ipra_ring
    exact le_congr same.eqSymm cost (le_trans step (Common.add_le_add ih (le_refl _)))

#print axioms sharp_double_upper
#print axioms sharp_scaled_dyadic

end LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper
