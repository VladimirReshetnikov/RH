import IPRADerivations.DiophantineNumberTheory.SignedEuclidean
import IPRADerivations.Core.OrderTactics

/-! A period in the two integral basis coordinates has a finite address
at the common torsion modulus `2 * N²`. The address does not use the
particular translate or theta value. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumPeriodResidue

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (quotient remainder euclidean subst_remainder same_remainder_difference)
open LeanProofs.IPRA.Common (pos_of_one_le')

variable {n : ℕ} {Γ : List (Fm PTm n)}

def modulus (N : PTm n) := two * (N*N)

def address (Q : PTm n) (a b : ZT n) := Q * remainder b Q + remainder a Q

ipra_subst modulus
ipra_subst address [ZT.subst, subst_remainder]

theorem modulus_positive (N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le one (modulus N) := by
  unfold modulus
  exact le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul Common.one_le_two (Common.mul_le_mul hN hN))

/-- The two signed Euclidean residues give one natural address below `Q²`.
Division of that address reads the two literal residue terms. -/
theorem digits (Q : PTm n) (a b : ZT n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] lt (address Q a b) (Q*Q) ⋏
      (rem (address Q a b) Q ≐ remainder a Q) ⋏
      (quo (address Q a b) Q ≐ remainder b Q) := by
  have ha := (euclidean a Q hQ).andE₂
  have hb := (euclidean b Q hQ).andE₂
  have upper := add_le_add_left (Q * remainder b Q) ha
  have next := mul_le_mul_left Q hb
  have hlt : Γ ⊢[PRAAx] lt (address Q a b) (Q*Q) :=
    le_trans (le_congr (by unfold address; ipra_ring) (by ipra_ring) upper) next
  have read := div_mod_unique_at (pos_of_one_le' Q hQ) (.eqRefl (address Q a b)) ha
  exact .andI hlt (.andI read.andE₂ read.andE₁)

/-- Equal addresses imply that both differences are exact signed multiples
of the common period modulus. -/
theorem collision (Q : PTm n) (a b c d : ZT n) (hQ : Γ ⊢[PRAAx] le one Q)
    (same : Γ ⊢[PRAAx] address Q a b ≐ address Q c d) :
    Γ ⊢[PRAAx] ZT.eq (a-c) (ZT.ofNat Q * (quotient a Q - quotient c Q)) ⋏
      ZT.eq (b-d) (ZT.ofNat Q * (quotient b Q - quotient d Q)) := by
  have u := digits Q a b hQ
  have v := digits Q c d hQ
  have sameRem := congrAp2 remF same (.eqRefl Q)
  have sameQuo := congrAp2 quoF same (.eqRefl Q)
  exact .andI
    (same_remainder_difference a c Q hQ
      (u.andE₂.andE₁.eqSymm.eqTrans (sameRem.eqTrans v.andE₂.andE₁)))
    (same_remainder_difference b d Q hQ
      (u.andE₂.andE₂.eqSymm.eqTrans (sameQuo.eqTrans v.andE₂.andE₂)))

#print axioms digits
#print axioms collision

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumPeriodResidue
