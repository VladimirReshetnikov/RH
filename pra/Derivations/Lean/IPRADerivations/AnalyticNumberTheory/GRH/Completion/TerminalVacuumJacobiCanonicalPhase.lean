import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiPointName
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumFourierPeriodRows

/-! On the principal CM basis the Jacobi multiplier uses the original
canonical semicharacter, given by the Riemann pairing with the conjugate
generator. The two sampled phases agree exactly by complete turns. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiCanonicalPhase

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient remainder euclidean)
open CharacterRootObservation (rootSample)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalVacuumFourierPeriodRows (basisConstant)
open TerminalVacuumJacobiLatticeLaw (characteristic multiplierIndex multiplier displace)
open TerminalVacuumJacobiPointName (nameF data name_at)
open TerminalVacuumJacobiScheduled (phase lattice_shift)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)
open TerminalVacuumPeriodPhase (pairing)
open TerminalVacuumSignedPhaseMod (phase_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def conjugateFirst (d : PTm n) (u v : ZT n) := u+ZT.ofNat (basisConstant d)*v
def conjugateSecond (u : ZT n) := -u

def canonicalCharacteristic (d : PTm n) (u v : ZT n) :=
  pairing (conjugateFirst d u v) (conjugateSecond u) u v

def canonicalIndex (d N : PTm n) (a b u v : ZT n) :=
  ZT.ofNat (num 8*N)*(ZT.ofNat N*canonicalCharacteristic d u v-pairing a b u v)

def canonicalMultiplier (d p N : PTm n) (a b u v : ZT n) :=
  rootSample p (phaseOrder N) (remainder (canonicalIndex d N a b u v) (phaseOrder N))

private def halfConsecutive (u : ZT n) :=
  let k := quotient u two
  let r := ZT.ofNat (remainder u two)
  ZT.ofNat two*(k*k+k*r)-k

private theorem consecutive_even (u : ZT n) :
    Γ ⊢[PRAAx] ZT.eq (u*u-u) (ZT.ofNat two*halfConsecutive u) := by
  let k := quotient u two
  let r := remainder u two
  have read := euclidean (Γ := Γ) u two Common.one_le_two
  have near : Γ ⊢[PRAAx] le r one := Order.le_of_lt_succ read.andE₂
  have square : Γ ⊢[PRAAx] r*r ≐ r := by
    have bit : Γ ⊢[PRAAx] (r ≐ zero) ⋎ (r ≐ one) :=
      .orE (lt_or_le zero r)
        (.orI₂ (le_antisymm near.wk Prf.hyp0))
        (.orI₁ (le_antisymm Prf.hyp0 (zero_le _)))
    exact Common.mul_self_eq_of_zero_or_one bit
  apply ZT.derive
  have e := ZT.toZ_eq read.andE₁
  have e' := natEq square
  simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_sub,ZT.toZ_ofNat,halfConsecutive] at e ⊢
  change ZT.toZ Γ u = 𝔞 two*ZT.toZ Γ k+𝔞 r at e
  change _ = 𝔞 two*(𝔞 two*(ZT.toZ Γ k*ZT.toZ Γ k+ZT.toZ Γ k*𝔞 r)-ZT.toZ Γ k)
  ipra_simps
  rw [e]
  linear_combination e'

/-- The actual sampled degree-one multiplier equals the canonical CM
pairing phase, including the signed torsion translation term. -/
theorem multiplier_agrees (d p N : PTm n) (a b u v : ZT n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] multiplier p N a b u v ≐ canonicalMultiplier d p N a b u v := by
  let k := halfConsecutive u+ZT.ofNat (succ (quo d (num 8)))*(v*v)
  have residual : Γ ⊢[PRAAx] ZT.eq (multiplierIndex N a b u v-canonicalIndex d N a b u v)
      (ZT.ofNat (phaseOrder N)*(-k)) := by
    have parity := ZT.toZ_eq (consecutive_even (Γ := Γ) u)
    ipra_lc [k,multiplierIndex,canonicalIndex,canonicalCharacteristic,conjugateFirst,
      conjugateSecond,basisConstant,characteristic,pairing,phaseOrder] -(8*(𝔞 N)^2)*parity
  exact phase_congr p (phaseOrder N) _ _ (-k) (order_positive N hN) residual

/-- The actual native normalized point name transforms by the
canonical CM phase at the same computed approximation precision. -/
theorem name_lattice_shift (s d N : PTm n) (a b u v : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] distanceBounded
      (ap2 nameF s (data N d (displace N a u) (displace N b v)))
      (qmul (canonicalMultiplier d (phase N d (unit s)) N a b u v)
        (ap2 nameF s (data N d a b))) one (unit s) :=
  distance_congr (name_at s N d _ _).eqSymm
    (qmul_congr (multiplier_agrees d (phase N d (unit s)) N a b u v hN) (name_at s N d a b).eqSymm)
    (.eqRefl _) (.eqRefl _) (lattice_shift N d (unit s) a b u v hN hd (unit_positive s))

#print axioms multiplier_agrees
#print axioms name_lattice_shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiCanonicalPhase
