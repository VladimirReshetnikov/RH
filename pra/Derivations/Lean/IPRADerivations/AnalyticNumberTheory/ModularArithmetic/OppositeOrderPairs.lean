import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.OppositeOrderSquare
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.UnitOrbitCount

/-! # Orbit lengths for a sign-changing action on unit labels

Even iterates act on the labels by powers of p². When the order of
−p is even, the orbit length on the two signs is exactly that order.
Counting one row per step therefore gives twice the totient. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.OppositeOrder

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_mul_left)
open ModularArithmetic (negativePower negative_even_power even_power_square)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord order_dvd_of_pow order_cong)
open ReducedResidues (unit_action_at subst_unitRank label)
open ReducedResidues.UnitOrbit (site cycleCount count_cycles)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p D s : PTm n}

theorem paired_power (p i : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] rem (pw (p*p) i) D ≐ rem (pw (negativePower p D one) (two*i)) D :=
  (rem_of_eq (even_power_square p i)).eqTrans (negative_even_power p D i hD).eqSymm

theorem paired_site (p i : PTm n) (hD : Γ ⊢[PRAAx] le one D) (hs : Γ ⊢[PRAAx] lt s (phi D)) :
    Γ ⊢[PRAAx] site D (p*p) s i ≐ site D (negativePower p D one) s (two*i) := by
  have hit := Division.rem_mul_congr_all (paired_power p i hD) (.eqRefl (rem (label D s) D))
  refine (unit_action_at D (pw (p*p) i) s hs).eqTrans ?_
  ipra_rw [hit] using [subst_unitRank]
  exact (unit_action_at D _ s hs).eqSymm

theorem paired_order (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (even : Γ ⊢[PRAAx] dvd two (order p D)) :
    Γ ⊢[PRAAx] order p D ≐ two * ord (p*p) D := by
  have pos := Common.pos_of_one_le hD
  have neg := opposite_unit cop (opposite p D hD)
  have sq := coprime_mul_left cop cop
  have split := factor_of_dvd even
  have half : Γ ⊢[PRAAx] dvd (ord (p*p) D) (quo (order p D) two) :=
    order_dvd_of_pow sq pos ((paired_power p _ hD).eqTrans
      ((rem_of_eq (congrAp2 powF split.eqSymm (.eqRefl _))).eqTrans (order_cong neg pos)))
  exact dvd_antisymm (order_dvd_of_pow neg pos
    ((paired_power p _ hD).eqSymm.eqTrans (order_cong sq pos)))
    (dvd_congr split.eqSymm (dvd_mul_pair (dvd_refl two) half))

/-- The number of square-action orbits times the extension degree is
the number of pairs of a reduced residue and a sign. -/
theorem paired_dimension (f : PTm 2) (x : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (cop : Γ ⊢[PRAAx] gcd p D ≐ one)
    (even : Γ ⊢[PRAAx] dvd two (order p D)) :
    Γ ⊢[PRAAx] order p D * cycleCount f D (p*p) x ≐ two * phi D := by
  have cycles := count_cycles f x hD (coprime_mul_left cop cop)
  exact (congrMul (paired_order hD cop even) (.eqRefl _)).eqTrans
    ((mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) cycles))

#print axioms paired_power
#print axioms paired_site
#print axioms paired_order
#print axioms paired_dimension

end LeanProofs.IPRA.AnalyticNumberTheory.OppositeOrder
