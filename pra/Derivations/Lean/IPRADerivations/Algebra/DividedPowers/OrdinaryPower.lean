import IPRADerivations.Algebra.DividedPowers.OrdinaryDilation
import IPRADerivations.Algebra.FiniteSeries.CommonPower

/-! # Internal exponents on ordinary jets

The exponent is a term of the arithmetic theory, so ordinary natural
powers only cover the special case of numerals. The internal program
has the same output on any two representatives of a jet. Its laws
therefore descend to the jet ring for every exponent. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

def jetPow (A : Jet c) (j : PTm n) : Jet c :=
  Quotient.lift (s := TableRing.tableSetoid c)
    (fun T => ofJet c (jetPower c.q c.F c.R c.S c.N T j))
    (fun _ _ h => of_jet_congr c (jet_power_of_eq c j ((of_jet_eq c).2 h))) A.val

theorem jetPow_ofJet (T j : PTm n) :
    jetPow c (ofJet c T) j = ofJet c (jetPower c.q c.F c.R c.S c.N T j) := rfl

theorem jetPow_congr (A : Jet c) {i j : PTm n} (h : Γ ⊢[PRAAx] i ≐ j) :
    jetPow c A i = jetPow c A j := by
  induction A using jet_ind c
  exact of_jet_congr c (jet_power_congr _ _ _ _ _ (.eqRefl _) h)

theorem jetPow_zero (A : Jet c) : jetPow c A zero = 1 := by
  induction A using jet_ind c
  exact of_jet_congr c (jet_power_zero _ _ _ _ _ _)

theorem jetPow_unit (j : PTm n) : jetPow c 1 j = 1 :=
  of_jet_congr c (jet_unit_power _ _ _ _ _ _ c.hq c.hF c.hR)

theorem jetPow_succ (A : Jet c) (j : PTm n) :
    jetPow c A (succ j) = jetPow c A j * A := by
  induction A using jet_ind c
  exact of_jet_congr c (jet_power_succ _ _ _ _ _ _ _)

theorem jetPow_add (A : Jet c) (i j : PTm n) :
    jetPow c A (i + j) = jetPow c A i * jetPow c A j := by
  induction A using jet_ind c
  exact of_jet_congr c (jet_power_add _ _ _ _ _ _ _ _ c.hq c.hF c.hR)

theorem jetPow_mul (A B : Jet c) (j : PTm n) :
    jetPow c (A * B) j = jetPow c A j * jetPow c B j := by
  induction A using jet_ind c
  induction B using jet_ind c
  exact of_jet_power_mul c _ _ _

theorem jetPow_pow (A : Jet c) (i j : PTm n) :
    jetPow c (jetPow c A i) j = jetPow c A (i * j) := by
  induction A using jet_ind c
  exact of_jet_congr c (jet_power_power _ _ _ _ _ _ _ _ c.hq c.hF c.hR)

theorem IsDilation.pow {c : TableContext Γ} {p : PTm n} {A : Jet c}
    (ha : IsDilation c p A) (j : PTm n) : IsDilation c p (jetPow c A j) := by
  induction A using jet_ind c
  exact ha.power j

variable [ModularCoefficients]

theorem jetPow_one (A : Jet c) : jetPow c A one = A := by
  rw [show (one : PTm n) = succ zero from rfl, jetPow_succ, jetPow_zero, _root_.one_mul]

theorem jetPow_two (A : Jet c) : jetPow c A two = A ^ 2 := by
  rw [show (two : PTm n) = succ one from rfl, jetPow_succ, jetPow_one, sq]

theorem rescale_jetPow (z : PTm n) (A : Jet c) (j : PTm n) :
    jetRescaleHom c z (jetPow c A j) = jetPow c (jetRescaleHom c z A) j := by
  induction A using jet_ind c
  exact rescale_jet_power c z _ j

#print axioms jetPow
#print axioms jetPow_ofJet
#print axioms jetPow_congr
#print axioms jetPow_zero
#print axioms jetPow_unit
#print axioms jetPow_succ
#print axioms jetPow_add
#print axioms jetPow_mul
#print axioms jetPow_pow
#print axioms IsDilation.pow
#print axioms jetPow_one
#print axioms jetPow_two
#print axioms rescale_jetPow

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
