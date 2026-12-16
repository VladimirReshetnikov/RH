import IPRADerivations.Algebra.DividedPowers.OrdinaryMultipleIteration
import IPRADerivations.Algebra.DividedPowers.OrdinaryInverse
import IPRADerivations.Algebra.FiniteSeries.WeightedInput
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.RSA
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CrtBijection

/-! # Multiplication by the prime modulus has Euler derivative zero

Let the modulus `p` of the table context be prime. By
`multiple_motion`, multiplication by `p` has weighted Euler velocity
`p T`, and `p` is zero in the coefficients. The weight `1 + 3U² − aT`
starts with the unit, so it is invertible. Hence `T d/dT` kills the
multiplication jet `scalarAction … p`: in characteristic `p` the series
of multiplication by `p` is a series in `T^p`. The prime is a term. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.AnalyticNumberTheory.RSA (fermat_unit_at)
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open TableRing (atLength)
open Coefficients
open Euler (Velocity)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

/-- The constant jet of the zero coefficient is zero. -/
theorem constant_coeff_zero : constant c (coeffZero c.q c.F) = 0 := by
  have pos := table_modulus_pos c
  have hz : Γ ⊢[PRAAx] coeffScale c.q c.F c.q (coeffUnit c.q c.F c.R c.S) ≐ coeffZero c.q c.F :=
    ModularCoefficients.coeff_scale_dvd _ _ _ _ pos (dvd_self' (Common.pos_of_one_le pos))
  have e : Γ ⊢[PRAAx] coeffAdd c.q c.F (coeffZero c.q c.F) (coeffZero c.q c.F) ≐ coeffZero c.q c.F :=
    (sum_congr _ _ (.eqRefl _) hz.eqSymm).eqTrans ((zero_scalar _ _ _ _ pos).eqTrans hz)
  have add : constant c (coeffAdd c.q c.F (coeffZero c.q c.F) (coeffZero c.q c.F)) =
      constant c (coeffZero c.q c.F) + constant c (coeffZero c.q c.F) := by
    unfold constant
    rw [of_jet_congr c (jet_const_add _ _ _ _ _), of_jet_add]
  rw [constant_congr c e] at add
  linear_combination -add

/-- At the modulus, the constant jet of the natural number vanishes. -/
theorem scalar_jet_modulus : scalarJet c c.q = 0 := by
  have pos := table_modulus_pos c
  have hz : Γ ⊢[PRAAx] coeffScale c.q c.F c.q (coeffUnit c.q c.F c.R c.S) ≐ coeffZero c.q c.F :=
    ModularCoefficients.coeff_scale_dvd _ _ _ _ pos (dvd_self' (Common.pos_of_one_le pos))
  exact (constant_congr c hz).trans (constant_coeff_zero c)

/-- A jet whose constant coefficient is zero becomes a unit after adding one. -/
theorem one_add_unit (V : PTm n) (hn : Γ ⊢[PRAAx] le one c.N)
    (hv : Γ ⊢[PRAAx] entry V zero ≐ coeffZero c.q c.F) : IsUnit (1 + ofJet c V) := by
  let t := jetAdd c.q c.F c.N (jetUnit c.q c.F c.R c.S c.N) V
  have pos := table_modulus_pos c
  have sq := unit_square c.q c.F c.R c.S c.hq c.hF c.hR
  have inv : ofJet c (inverseUnit c.q c.F c.R c.S c.N t) * ofJet c t = 1 := by
    refine inverse_unit c t hn ?_
    refine (jet_add_at _ _ _ _ _ zero hn).eqTrans ((add_comm_vec _ _ _ _).eqTrans ?_)
    exact (sum_congr _ _ hv ((jet_unit_at_zero _ _ _ _ _ hn).eqTrans sq.eqSymm)).eqTrans
      ((zero_add_product _ _ _ _ _ _ pos).eqTrans sq)
  have ht : ofJet c t = 1 + ofJet c V := by
    simp only [t, of_jet_add, of_jet_one]
  rw [ht] at inv
  exact ⟨⟨1 + ofJet c V, ofJet c (inverseUnit c.q c.F c.R c.S c.N t),
    by rw [_root_.mul_comm]; exact inv, inv⟩, rfl⟩

/-- Multiplication by the prime modulus `p` has Euler derivative zero: both coordinates
of `p` times the formal point are killed by `T d/dT`. The second is `scalarAction … p`. -/
theorem prime_euler_zero (a : PTm n) (hp : Γ ⊢[PRAAx] prime c.q) :
    let t := atLength c (succ c.N)
    let U := cubicIteration c.q c.F c.R c.S c.N a c.N
    let Y := indeterminateJet c.q c.F c.R c.S (succ c.N)
    eulerD t (ofJet t (fstT (pointIteration c.q c.F c.R c.S (succ c.N) a U Y (pred c.q)))) = 0 ∧
    eulerD t (ofJet t (sndT (pointIteration c.q c.F c.R c.S (succ c.N) a U Y (pred c.q)))) = 0 := by
  intro t U Y
  have pos := table_modulus_pos c
  have hn : Γ ⊢[PRAAx] le one (succ c.N) := Common.one_le_succ c.N
  obtain ⟨_, gx, gy⟩ := (motion_iff t a U Y _ _ (pred c.q)).mp (multiple_motion c a (pred c.q))
  -- the speed `succ (pred p) = p` vanishes
  have res : Γ ⊢[PRAAx] rem (succ (pred c.q)) c.q ≐ rem c.q c.q :=
    congrAp2 remF (prime_eq_succ_pred hp).eqSymm (.eqRefl _)
  have hs : scalarJet t (succ (pred c.q)) = 0 :=
    (constant_congr t (coeff_scalar_congr t.q t.F t.R t.S _ _ pos res)).trans (scalar_jet_modulus t)
  -- the weight is one plus a jet with zero constant coefficient
  have hU0 : Γ ⊢[PRAAx] entry U zero ≐ coeffZero c.q c.F := cubic_iteration_initial _ _ _ _ _ _ _ pos
  have hY0 : Γ ⊢[PRAAx] entry Y zero ≐ coeffZero c.q c.F :=
    jet_monomial_miss _ _ _ _ _ _ (Common.lt_succ_of_le (zero_le c.N)) (.impI (succ_ne_zero Prf.hyp0))
  let V := jetAdd t.q t.F t.N
    (jetMul t.q t.F t.R t.S t.N U (jetAdd t.q t.F t.N U (jetAdd t.q t.F t.N U U)))
    (jetScale t.q t.F t.N (pred t.q) (jetMul t.q t.F t.R t.S t.N Y (jetConst t.q t.F t.N a)))
  have hz : Γ ⊢[PRAAx] coeffScale c.q c.F c.q (coeffUnit c.q c.F c.R c.S) ≐ coeffZero c.q c.F :=
    ModularCoefficients.coeff_scale_dvd _ _ _ _ pos (dvd_self' (Common.pos_of_one_le pos))
  have zz : Γ ⊢[PRAAx] coeffAdd c.q c.F (coeffZero c.q c.F) (coeffZero c.q c.F) ≐ coeffZero c.q c.F :=
    (sum_congr _ _ (.eqRefl _) hz.eqSymm).eqTrans ((zero_scalar _ _ _ _ pos).eqTrans hz)
  have hV : Γ ⊢[PRAAx] entry V zero ≐ coeffZero c.q c.F := by
    have m1 := (jet_mul_at_zero _ _ c.R c.S _ U (jetAdd c.q c.F (succ c.N) U (jetAdd c.q c.F (succ c.N) U U))
      pos hn).eqTrans ((mul_pair_congr _ _ _ _ hU0 (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _))
    have m2 := (jet_mul_at_zero _ _ c.R c.S _ Y (jetConst c.q c.F (succ c.N) a) pos hn).eqTrans
      ((mul_pair_congr _ _ _ _ hY0 (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _))
    have s2 := (jet_scale_at c.q c.F (succ c.N) (pred c.q) _ zero hn).eqTrans
      ((scalar_right_congr _ _ _ m2).eqTrans (scalar_zero_vec _ _ _))
    exact (jet_add_at _ _ _ _ _ zero hn).eqTrans ((sum_congr _ _ m1 s2).eqTrans zz)
  have unit := one_add_unit t V hn hV
  have hw : 1 + ofJet t V = 1 + 3 * ofJet t U ^ 2 - constant t a * ofJet t Y := by
    simp only [V, of_jet_add, of_jet_mul, of_jet_neg]
    unfold constant
    ring
  rw [hw] at unit
  beta_reduce at gx gy
  have gx' : (1 + 3 * ofJet t U ^ 2 - constant t a * ofJet t Y) *
      eulerD t (ofJet t (fstT (pointIteration c.q c.F c.R c.S (succ c.N) a U Y (pred c.q)))) =
      (1 + 3 * ofJet t U ^ 2 - constant t a * ofJet t Y) * 0 := by
    rw [gx, hs]
    ring
  have gy' : (1 + 3 * ofJet t U ^ 2 - constant t a * ofJet t Y) *
      eulerD t (ofJet t (sndT (pointIteration c.q c.F c.R c.S (succ c.N) a U Y (pred c.q)))) =
      (1 + 3 * ofJet t U ^ 2 - constant t a * ofJet t Y) * 0 := by
    rw [gy, hs]
    ring
  exact ⟨unit.mul_left_cancel gx', unit.mul_left_cancel gy'⟩

#print axioms prime_euler_zero

/-- At a prime modulus, a jet killed by `T d/dT` has zero reduced rows at indices prime
to the modulus. -/
theorem rows_of_euler_zero (Z i : PTm n) (hp : Γ ⊢[PRAAx] prime c.q) (hi : Γ ⊢[PRAAx] lt i c.N)
    (hnd : Γ ⊢[PRAAx] neg (dvd c.q i))
    (h0 : ofJet c (jetEuler c.q c.F c.N Z) = ofJet c (jetZero c.q c.F c.N)) :
    Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) (entry Z i) ≐ coeffZero c.q c.F := by
  let u := coeffUnit c.q c.F c.R c.S
  have pos := table_modulus_pos c
  have e := entry_congr ((of_jet_eq c).mp h0) (.eqRefl i)
  -- `u · (i · z_i) = 0`
  have hz : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S u (coeffScale c.q c.F i (entry Z i)) ≐ coeffZero c.q c.F :=
    (mul_pair_congr _ _ _ _ (.eqRefl u) (jet_euler_at _ _ _ _ _ hi).eqSymm).eqTrans
      ((jet_act_at _ _ _ _ _ _ _ _ hi).eqSymm.eqTrans (e.eqTrans ((jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans
        ((mul_pair_congr _ _ _ _ (.eqRefl u) (jet_zero_at _ _ _ _ hi)).eqTrans (empty_product _ _ _ _ _)))))
  have hz' : Γ ⊢[PRAAx] coeffScale c.q c.F i (coeffMul c.q c.F c.R c.S u (entry Z i)) ≐ coeffZero c.q c.F :=
    (coeff_scalar_right _ _ _ _ _ _ _ pos c.hF).eqSymm.eqTrans hz
  -- `i^(p−2)` inverts `i` modulo `p`
  have hc := prime_eq_succ_succ hp
  have hpred : Γ ⊢[PRAAx] pred c.q ≐ succ (monus c.q two) := (congrPred hc).eqTrans (pred_succ _)
  have hone : Γ ⊢[PRAAx] rem one c.q ≐ one :=
    rem_small (prime_eq_succ_pred hp) (le_trans (Common.succ_le_succ (Common.one_le_succ zero)) hp.andE₁)
  have inv : Γ ⊢[PRAAx] rem (pw i (monus c.q two) * i) c.q ≐ one := by
    refine Prf.eqTrans ?_ ((fermat_unit_at hp hnd).eqTrans hone)
    refine congrAp2 remF ((pw_succ _ _).eqSymm.eqTrans ?_) (.eqRefl _)
    exact congrAp2 powF hpred.eqSymm (.eqRefl i)
  exact coeff_zero_of_unit_scale c.q c.F i _ _ pos inv (one_product _ _ _ _ _ _ pos) hz'

/-- In characteristic `p`, the rows of the multiplication series of `p` at indices
prime to `p` are zero: the reduced entry of `scalarAction … p` at such an index vanishes. -/
theorem prime_rows (a i : PTm n) (hp : Γ ⊢[PRAAx] prime c.q) (hi : Γ ⊢[PRAAx] lt i (succ c.N))
    (hnd : Γ ⊢[PRAAx] neg (dvd c.q i)) :
    Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S)
      (entry (sndT (pointIteration c.q c.F c.R c.S (succ c.N) a (cubicIteration c.q c.F c.R c.S c.N a c.N)
        (indeterminateJet c.q c.F c.R c.S (succ c.N)) (pred c.q))) i) ≐ coeffZero c.q c.F :=
  rows_of_euler_zero (atLength c (succ c.N)) _ i hp hi hnd (prime_euler_zero c a hp).2

/-- The same for the first coordinate of `p` times the formal point. -/
theorem prime_rows_fst (a i : PTm n) (hp : Γ ⊢[PRAAx] prime c.q) (hi : Γ ⊢[PRAAx] lt i (succ c.N))
    (hnd : Γ ⊢[PRAAx] neg (dvd c.q i)) :
    Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S)
      (entry (fstT (pointIteration c.q c.F c.R c.S (succ c.N) a (cubicIteration c.q c.F c.R c.S c.N a c.N)
        (indeterminateJet c.q c.F c.R c.S (succ c.N)) (pred c.q))) i) ≐ coeffZero c.q c.F :=
  rows_of_euler_zero (atLength c (succ c.N)) _ i hp hi hnd (prime_euler_zero c a hp).1

#print axioms rows_of_euler_zero
#print axioms prime_rows
#print axioms prime_rows_fst

#print axioms constant_coeff_zero
#print axioms scalar_jet_modulus
#print axioms one_add_unit

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
