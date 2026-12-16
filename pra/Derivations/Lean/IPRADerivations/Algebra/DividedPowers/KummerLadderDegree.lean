import IPRADerivations.Algebra.DividedPowers.KummerLadderStep
import IPRADerivations.Algebra.DividedPowers.KummerLadderTopStep

/-! # The degree bound for multiplication by an odd number

For the curve `y² + a x y = x + x³` over any packet of odd modulus and any
parameter `a`, run the Kummer ladder for `m < 2^K` to its last step. Its first
pair `(B, V)` satisfies `T^(2K) · (V(x) − x_m · B(x)) = 0` in the jet ring, where
`x` is the formal first coordinate and `x_m` the first coordinate of the `m`-th
multiple (`ladder_eval`). Both `B` and `V` vanish above degree `m²`, and the
coefficients at `m²` are fixed by the parity of `m` (`ladder_top`).

For odd `m` the numerator `V` has coefficient `1` at `m²` and `B` has `0`
there (`multiplication_degree_odd`): the first coordinate of `[m]` is a quotient
whose numerator is monic of degree `m²` and whose denominator has smaller
degree. Nothing here needs `m` prime, a particular parameter or a particular
packet. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Coefficients TableRing

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

omit [Coefficients] [ModularCoefficients] in
/-- After all `K` steps the ladder index is `m` itself. -/
theorem ladder_index_last (m K : PTm n) : Γ ⊢[PRAAx] quo m (pw two (monus K K)) ≐ m := by
  have q1one : Γ ⊢[PRAAx] one ≐ succ zero := .eqRefl _
  have quo1 : Γ ⊢[PRAAx] quo m one ≐ m :=
    (div_mod_unique_at (x := m) (d := one) (c := zero) (q := m) (r := zero) q1one (by ipra_ring)
      (le_refl one)).andE₁
  exact (congrAp2 quoF (.eqRefl m) ((congrAp2 powF (monus_self K) (.eqRefl two)).eqTrans (pw_zero two))).eqTrans
    quo1

/-- The first pair of the finished ladder for `m < 2^K`: the evaluation identity up to
`T^(2K)` and the degree bound `m²` with the top coefficients given by the parity of `m`. -/
theorem multiplication_degree (c : TableContext Γ) (a h m K : PTm n)
    (hq : Γ ⊢[PRAAx] c.q ≐ succ (h + h)) (hN : Γ ⊢[PRAAx] le two c.N)
    (hmK : Γ ⊢[PRAAx] lt m (pw two K))
    (range : Γ ⊢[PRAAx] lt (succ (succ (succ m * succ m))) (succ c.N)) :
    let P := fstT (kummerLadder c.q c.F c.R c.S (succ c.N) (jetConst c.q c.F (succ c.N) a) m K K)
    Γ ⊢[PRAAx] pairEvalFm c.q c.F c.R c.S c.N a
        (jetPower c.q c.F c.R c.S (succ c.N) (indeterminateJet c.q c.F c.R c.S (succ c.N)) (K + K))
        (xOf c.q c.F c.R c.S c.N a m) P ⋏
      topFm c.q c.F c.R c.S (succ c.N) P m := by
  intro P
  have last := ladder_index_last (Γ := Γ) m K
  have E := ladder_eval c a h m K K hq hN hmK (le_refl K)
  unfold ladderEvalFm at E
  have T := ladder_top c.q c.F c.R c.S (succ c.N) a m K K c.hq c.hF c.hR (le_trans hN (le_succ_self _)) hmK
    (le_refl K) range
  unfold ladderTopFm at T
  refine .andI ?_ (top_congr _ _ _ _ _ (.eqRefl _) last.eqSymm (top_of_cut _ _ _ _ _ _ _ T.andE₁))
  have ex := xof_congr c.q c.F c.R c.S c.N a last
  ipra_rw [ex.eqSymm] using [subst_pairEvalFm]
  exact E.andE₁

/-- For odd `m` the numerator of `[m]` is monic of degree `m²` and the denominator has
no term of degree `m²`. -/
theorem multiplication_degree_odd (c : TableContext Γ) (a h g m K : PTm n)
    (hq : Γ ⊢[PRAAx] c.q ≐ succ (h + h)) (hN : Γ ⊢[PRAAx] le two c.N)
    (hodd : Γ ⊢[PRAAx] m ≐ succ (g + g)) (hmK : Γ ⊢[PRAAx] lt m (pw two K))
    (range : Γ ⊢[PRAAx] lt (succ (succ (succ m * succ m))) (succ c.N)) :
    let P := fstT (kummerLadder c.q c.F c.R c.S (succ c.N) (jetConst c.q c.F (succ c.N) a) m K K)
    Γ ⊢[PRAAx] pairEvalFm c.q c.F c.R c.S c.N a
        (jetPower c.q c.F c.R c.S (succ c.N) (indeterminateJet c.q c.F c.R c.S (succ c.N)) (K + K))
        (xOf c.q c.F c.R c.S c.N a m) P ⋏
      (jetVanishAbove c.q c.F (succ c.N) (fstT P) (m * m) ⋏
        (jetVanishAbove c.q c.F (succ c.N) (sndT P) (m * m) ⋏
          ((entry (fstT P) (m * m) ≐ coeffZero c.q c.F) ⋏
            (entry (sndT P) (m * m) ≐ coeffUnit c.q c.F c.R c.S)))) := by
  intro P
  have D := multiplication_degree c a h m K hq hN hmK range
  have top := D.andE₂
  unfold topFm at top
  have rem1 : Γ ⊢[PRAAx] rem m two ≐ one := (congrAp2 remF hodd (.eqRefl two)).eqTrans (rem_double_succ g)
  exact .andI D.andE₁ (.andI top.andE₁ (.andI top.andE₂.andE₁
    (.andI (top.andE₂.andE₂.andE₁.eqTrans (pick_one _ _ rem1))
      (top.andE₂.andE₂.andE₂.eqTrans (pick_one _ _ rem1)))))

#print axioms ladder_index_last
#print axioms multiplication_degree
#print axioms multiplication_degree_odd

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
