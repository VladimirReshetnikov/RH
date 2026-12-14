import IPRADerivations.Algebra.FiniteSeries.FourierPoints
import IPRADerivations.Algebra.FiniteSeries.PrimeScalar

/-! # The Fourier frame with one scale and a constant multiplicity -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.OppositeResidues

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def fourierTable (p F R S t m Z K a : PTm n) :=
  characterTable p F R S t m (coeffScale p F a (coeffUnit p F R S)) (pointTable p F R S t Z K)
omit [Coefficients] in
ipra_subst fourierTable [subst_characterTable,subst_pointTable,subst_coeffScale,subst_coeffUnit]

/-- The scalar congruence incorporates the number of rows, the
multiplicity and the square of the common scale. -/
theorem fourier_frame [ModularCoefficients] (p F R S Z m t K a w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hm : Γ ⊢[PRAAx] le one m) (root : Γ ⊢[PRAAx] separatedPowers p F R S Z m)
    (inj : Γ ⊢[PRAAx] distinctResidues m t K)
    (norm : Γ ⊢[PRAAx] rem (m*w*(a*a)) p ≐ one) :
    Γ ⊢[PRAAx] dualFrame p F R S t (fourierTable p F R S t m Z K a)
      (fourierTable p F R S t m Z (oppositeTable m t K) a) (constantWeights m w) m :=
  character_dual_frame _ _ _ _ _ _ _ _ _ _ hp.andE₁ hF hR
    (prime_scalar_normalized _ _ _ _ _ _ _ hp hF hR norm)
    (fourier_points _ _ _ _ _ _ _ _ hp.andE₁ hF hR hm root inj)

theorem fourier_partner [ModularCoefficients] (p F R S Z m t K a e u j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hm : Γ ⊢[PRAAx] le one m) (root : Γ ⊢[PRAAx] separatedPowers p F R S Z m)
    (hu : Γ ⊢[PRAAx] lt u t) (hj : Γ ⊢[PRAAx] lt j t)
    (cong : Γ ⊢[PRAAx] rem (entry K u * pw p e + entry K j) m ≐ zero) :
    Γ ⊢[PRAAx] frobeniusPartner p F R S (fourierTable p F R S t m Z K a)
      (fourierTable p F R S t m Z (oppositeTable m t K) a) e m u j :=
  character_partner _ _ _ _ _ _ _ _ _ _ _ _ hp.andE₁ hF hR hu hj
    (prime_scalar_power _ _ _ _ _ _ hp hF hR)
    (point_power _ _ _ _ _ _ _ _ _ _ _ _ hp.andE₁ hF hR root.andE₁ hu hj
      (opposite_residue _ _ _ _ _ hm hj cong))

def residueRoute (p m t K e T : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift t) ⟶
    rem (entry (Syn.shift K) (var 0) * pw (Syn.shift p) (Syn.shift e) +
      entry (Syn.shift K) (entry (Syn.shift T) (var 0))) (Syn.shift m) ≐ zero)
omit [Coefficients] in
ipra_subst residueRoute [rem,pw,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem fourier_columns [ModularCoefficients] (p F R S Z m t K a e T : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F))
    (hm : Γ ⊢[PRAAx] le one m) (root : Γ ⊢[PRAAx] separatedPowers p F R S Z m)
    (into : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶ lt (entry (Syn.shift T) (var 0)) (Syn.shift t)))
    (cong : Γ ⊢[PRAAx] residueRoute p m t K e T) :
    Γ ⊢[PRAAx] columnPartners p F R S t (fourierTable p F R S t m Z K a)
      (fourierTable p F R S t m Z (oppositeTable m t K) a) e m T := by
  unfold columnPartners
  unfold residueRoute at cong
  ipra_enter [hu] with [hp,hF,hR,hm,root] using [pw,subst_prime,subst_separatedPowers,
    subst_fourierTable,subst_oppositeTable]
  exact fourier_partner _ _ _ _ _ _ _ _ _ _ _ _ hp hF hR hm root hu
    (into.allOpen.wk.impE hu) (cong.allOpen.wk.impE hu)

#print axioms fourier_frame
#print axioms fourier_partner
#print axioms fourier_columns

end LeanProofs.IPRA.Algebra.FiniteSeries
