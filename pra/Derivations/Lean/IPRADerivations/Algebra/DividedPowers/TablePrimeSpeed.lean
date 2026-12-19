import IPRADerivations.Algebra.DividedPowers.TablePrimeVelocity
import IPRADerivations.Algebra.DividedPowers.TableMonomial
import IPRADerivations.Algebra.FiniteSeries.MonomialUnit

/-! # A speed under a rescaling of square −p

For α divisible by ρ and α² = −p, the rescaled summand contributes
a multiple of pρ to the prime row. The linear correction has no
prime row and its coefficient is divisible by ρ. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

theorem constant_table_power_succ (α i : PTm n) :
    constantTable c (coeffPower c.q c.F c.R c.S α (succ i)) =
      constantTable c (coeffPower c.q c.F c.R c.S α i) * constantTable c α := by
  rw [constant_table_congr c (coeff_power_succ _ _ _ _ _ _), constant_table_mul]

theorem row_rescale (i α v : PTm n) (hi : Γ ⊢[PRAAx] lt i c.N) :
    row c i hi (ofTable c (jetRescale c.q c.F c.R c.S (succ c.N) α v)) =
      constantTable c (coeffPower c.q c.F c.R c.S α i) * row c i hi (ofTable c v) := by
  rw [row_table, constant_table_congr c
    (jet_rescale_at _ _ _ _ _ _ _ _ (lt_of_lt_of_le hi (le_succ_self _))), constant_table_mul]
  rfl

theorem linear_factor (e : PTm n) :
    let W := jetMonomial c.q c.F (succ c.N) one
    ofTable c (W e) = constantTable c e * ofTable c (W (coeffUnit c.q c.F c.R c.S)) := by
  intro W
  let u := coeffUnit c.q c.F c.R c.S
  have act (x y : PTm n) : constantTable c x * ofTable c (W y) =
      ofTable c (W (coeffMul c.q c.F c.R c.S x y)) :=
    (of_table_act_long c _ _ _ (le_succ_self _)).symm.trans
      (of_table_congr c (jet_act_monomial _ _ _ _ _ _ _ _ (table_modulus_pos c)))
  have eq := act u e
  rw [show constantTable c u = 1 from rfl, _root_.one_mul] at eq
  refine eq.trans (Eq.trans ?_ (act e u).symm)
  exact of_table_congr c (jet_monomial_congr _ _ _ (.eqRefl _)
    (coeff_mul_comm _ _ _ _ _ _ (table_modulus_pos c) c.hF))

theorem row_prime_speed (p ρ α e v : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt p c.N)
    (square : constantTable c α ^ 2 = -tableScalar c p)
    (factor : ∃ M : Carrier c, constantTable c α = constantTable c ρ * M) :
    let V := jetRescale c.q c.F c.R c.S (succ c.N) α v
    let W := jetMonomial c.q c.F (succ c.N) one e
    let S := tableScalar c p * ofTable c v - constantTable c α * ofTable c V + ofTable c W
    ∃ Z : Carrier c, row c p hi S =
      tableScalar c p * row c p hi (ofTable c v) + tableScalar c p * constantTable c ρ * Z := by
  intro V W S
  obtain ⟨M,hm⟩ := factor
  let w := coeffPower c.q c.F c.R c.S α (pred (pred p))
  have ep := (Common.pos_of_two_le hp.andE₁)
  have large := Common.le_of_lt_succ (le_congr (.eqRefl two) ep hp.andE₁)
  have j := ep.eqTrans (congrSucc (Common.pos_of_one_le large))
  have power : constantTable c (coeffPower c.q c.F c.R c.S α p) =
      constantTable c w * (-tableScalar c p) := by
    refine (constant_table_congr c (coeff_power_congr _ _ _ _ (.eqRefl α) j)).trans ?_
    rw [constant_table_power_succ, constant_table_power_succ, _root_.mul_assoc, ← _root_.pow_two, square]
  have low : row c p hi (ofTable c W) = 0 := by
    exact (constant_table_congr c (jet_monomial_miss _ _ _ _ _ _
      (lt_of_lt_of_le hi (le_succ_self _)) (Common.ne_of_lt hp.andE₁))).trans (constant_table_zero c)
  refine ⟨M * constantTable c w * row c p hi (ofTable c v), ?_⟩
  unfold S V
  rw [row_add, low, row_sub, row_scalar, row_act, row_rescale, power, hm]
  ring

theorem speed_factor (p ρ α e v : PTm n) (hn : Γ ⊢[PRAAx] le one c.N)
    (hv : row c zero hn (ofTable c v) = 0)
    (square : constantTable c α ^ 2 = -tableScalar c p)
    (factor : ∃ M : Carrier c, constantTable c α = constantTable c ρ * M)
    (corr : ∃ A : Carrier c, constantTable c e = constantTable c ρ * A) :
    let V := jetRescale c.q c.F c.R c.S (succ c.N) α v
    let W := jetMonomial c.q c.F (succ c.N) one e
    let S := tableScalar c p * ofTable c v - constantTable c α * ofTable c V + ofTable c W
    (∃ L : Carrier c, tableScalar c p = constantTable c ρ * L) ∧
      ∃ Q : Carrier c, S = constantTable c ρ * Q ∧ row c zero hn Q = 0 := by
  intro V W S
  let t := ofTable c
  let Z := jetMonomial c.q c.F (succ c.N) one (coeffUnit c.q c.F c.R c.S)
  obtain ⟨M,hm⟩ := factor
  obtain ⟨A,ha⟩ := corr
  let L := -(M * constantTable c α)
  have hL : tableScalar c p = constantTable c ρ * L := by
    unfold L
    linear_combination square - constantTable c α * hm
  refine ⟨⟨L,hL⟩, L * t v - M * t V + A * t Z, ?_, ?_⟩
  · have hw : t W = constantTable c e * t Z := linear_factor c e
    change tableScalar c p * t v - constantTable c α * t V + t W = _
    rw [hw,ha,hm,hL]
    ring
  · have hz := row_initial_zero c (X := Z) hn (linear_initial _ _ _ _ (Common.one_le_succ _))
    unfold t V
    rw [row_add c zero hn, row_sub c zero hn, row_zero_mul c hn, row_zero_mul c hn,
      row_zero_mul c hn, hz, row_rescale c zero α v hn, hv]
    ring

#print axioms constant_table_power_succ
#print axioms row_rescale
#print axioms linear_factor
#print axioms row_prime_speed
#print axioms speed_factor

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
