import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullKroneckerRoot

/-! Read the two orientations as full residue vectors. In the forward
Frobenius case p^e is itself an exponent digit, so the same radix box
controls the output degree. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open HeckeColengthResidueUnitSearch (coordinateVector)
open HeckeColengthSelectedDeterminant (residueWordVector)
open HeckeColengthMonicResidueRepack (subst_packResidueVector)
open TerminalRowMultiplicity (subst_digitRows)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem kronecker_raise (p J b e i : PTm n) :
    Γ ⊢[PRAAx] kroneckerWeight p J b i * pw p e ≐ kroneckerWeight p (J+e) b i := by
  unfold kroneckerWeight
  ipra_rw [pw_add]
  ipra_ring

theorem kronecker_raised_lt (p J b F e i L : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt i L) (hb : Γ ⊢[PRAAx] lt (pw p e) b)
    (hF : Γ ⊢[PRAAx] le (pw p J * pw b L) F) :
    Γ ⊢[PRAAx] lt (kroneckerWeight p (J+e) b i) F :=
  lt_congr (kronecker_raise p J b e i) (.eqRefl _) (kronecker_power_lt p J b F i L _ hp hi hb hF)

private theorem right_monomial (p F X t e j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] rightWord p F X t e ≐ pw p j) :
    Γ ⊢[PRAAx] rightEntry p F X t e ≐ coordinateVector F j := by
  unfold rightEntry
  ipra_rw [h] using [residueWordVector,subst_digitRows]
  exact (monomial_decode p F j hp.andE₁).eqSymm

theorem kronecker_source_entry (p J b F e i t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (he : Γ ⊢[PRAAx] le e J)
    (low : Γ ⊢[PRAAx] lt (kroneckerWeight p J b i) F) (src : Γ ⊢[PRAAx] t ≐ zero) :
    Γ ⊢[PRAAx] rightEntry p F (coordinateVector F (kroneckerWeight p J b i)) t e ≐
      coordinateVector F (kroneckerWeight p (monus J e) b i) := by
  refine right_monomial p F _ t e _ hp ((source_word _ _ _ _ _ src).eqTrans ?_)
  ipra_rw [packed_monomial p F _ hp low] using [subst_frobRoot]
  exact kronecker_root_word p J e b F i hp he low

theorem kronecker_partner_entry (p J b F e i L t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt i L) (hb : Γ ⊢[PRAAx] lt (pw p e) b)
    (hF : Γ ⊢[PRAAx] le (pw p J * pw b L) F) (dst : Γ ⊢[PRAAx] neg (t ≐ zero)) :
    Γ ⊢[PRAAx] rightEntry p F (coordinateVector F (kroneckerWeight p J b i)) t e ≐
      coordinateVector F (kroneckerWeight p (J+e) b i) := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have two := lt_of_le_of_lt (pw_one_le pos e) hb
  have low := lt_of_lt_of_le (kronecker_weight_lt p J b i L pos two hi) hF
  have high := kronecker_raised_lt p J b F e i L pos hi hb hF
  have step := kronecker_frob_word p (J+e) e b F i hp (le_add_left e J) high
  ipra_rw [add_monus] at step using [subst_kroneckerWeight,WordField.subst_conjugate]
  refine right_monomial p F _ t e _ hp ((partner_word _ _ _ _ _ dst).eqTrans ?_)
  ipra_rw [packed_monomial p F _ hp low] using [WordField.subst_conjugate]
  exact step

#print axioms kronecker_raise
#print axioms kronecker_raised_lt
#print axioms kronecker_source_entry
#print axioms kronecker_partner_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
