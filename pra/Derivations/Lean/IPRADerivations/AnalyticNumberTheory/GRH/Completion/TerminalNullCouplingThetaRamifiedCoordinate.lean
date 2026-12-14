import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRamifiedScalar

/-! # The ramified coordinate from the prime-field generator

Use the same residue generator as the scalar symmetry and twist tests.
Its lifted integer action gives the entire orbit polynomial, so the
change of variable needs no separate endomorphism or coefficient test. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing (scalarAction subst_scalarAction)
open Primes (prime)
open ModularArithmetic (primePowerInverse subst_primePowerInverse teichmullerPower subst_teichmullerPower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def ramifiedCoordinate (p k D R S d a w : PTm n) :=
  let q := pw p k
  let Z := primeLift p k D R S w
  let g := scalarAction q D R S d a (teichmullerPower p k w)
  orbitCoordinate q D R S d Z g (pred p) (primePowerInverse p k (pred p))
ipra_subst ramifiedCoordinate [subst_orbitCoordinate,subst_primePowerInverse,subst_primeLift,
  subst_scalarAction,subst_teichmullerPower,pw]

theorem ramified_coordinate_change (p k D R S d a w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) D))
    (hd : Γ ⊢[PRAAx] le one d) (hw : Γ ⊢[PRAAx] neg (dvd p w))
    (gen : Γ ⊢[PRAAx] primitiveResidue p k D R S (primeLift p k D R S w) (pred (pw p one))) :
    let q := pw p k
    let E := ramifiedCoordinate p k D R S d a w
    Γ ⊢[PRAAx] jetVanish q D (succ d) E two ⋏ curveParameter p k D (pred p) R S d a ≐
      evalJet q D R S d (succ d) (translatedCoordinate p k D R S d a) (coordinateGenerator q D R S d E) := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have size := (prime_eq_succ_pred hp).eqSymm.eqTrans (pw_one p).eqSymm
  have seed := orbit_seed p k D R S (primeLift p k D R S w) one (pred p) hp hk hD hR
    (le_refl one) size (prime_lift_period _ _ _ _ _ _ _ hp hk hD hR hw) gen
  have init := translated_coordinate_initial p k D R S d a hp hq hD hR hd
  have div := translated_coordinate_divisible p k D R S d a hp hq hD hR
  have fix := translated_coordinate_fixed p k D R S d a hq hD hR
  have sym := translated_prime_lift p k D R S d a w hp hq hD hR hd hw
  exact orbit_coordinate _ _ _ _ _ _ _ _ _ _ _ hq hD hR hd seed.andE₁
    seed.andE₂.andE₁ seed.andE₂.andE₂ init.andE₁ init.andE₂ div fix sym

theorem ramified_coordinate_of_packet (p d D R S U V a w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (packet : Γ ⊢[PRAAx] parameterPacket (pw p (d+d)) p D (pred p) R S U V)
    (hw : Γ ⊢[PRAAx] neg (dvd p w))
    (gen : Γ ⊢[PRAAx] primitiveResidue p (d+d) D R S (primeLift p (d+d) D R S w) (pred (pw p one))) :
    let q := pw p (d+d)
    let E := ramifiedCoordinate p (d+d) D R S d a w
    Γ ⊢[PRAAx] jetVanish q D (succ d) E two ⋏ curveParameter p (d+d) D (pred p) R S d a ≐
      evalJet q D R S d (succ d) (translatedCoordinate p (d+d) D R S d a) (coordinateGenerator q D R S d E) := by
  have hd : Γ ⊢[PRAAx] le one d := by
    have hq := packet.andE₂.andE₁
    ipra_cases (zero_or_succ d) as [z,pos] with [hq]
    · ipra_rw [z,add_zero,pw_zero] at hq using [pw]
      exact le_lt_absurd _ hq (le_refl two)
    · exact Common.one_le_of_pos pos
  have dim := packet.andE₂.andE₂.andE₂.andE₂.andE₂
  exact ramified_coordinate_change p (d+d) D R S d a w hp (le_trans hd (le_add_right d d))
    (le_trans Common.one_le_two dim.andE₁) dim.andE₂.andE₁ hd hw gen

#print axioms subst_ramifiedCoordinate
#print axioms ramified_coordinate_change
#print axioms ramified_coordinate_of_packet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
