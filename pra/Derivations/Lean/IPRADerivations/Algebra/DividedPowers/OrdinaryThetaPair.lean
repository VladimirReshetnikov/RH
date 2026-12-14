import IPRADerivations.Algebra.DividedPowers.OrdinaryRescale

/-! # Two operations on the theta addition law

Multiplication by a factor satisfying the parallelogram identity
leaves the last factor unchanged. Rescaling the independent
variable then changes both T and X by the same substitution. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients] (c : TableContext Γ)

def ThetaPair (X T r s : PTm n) : Prop :=
  let D := jetRescale c.q c.F c.R c.S c.N
  let plus := coeffAdd c.q c.F r s
  let minus := coeffAdd c.q c.F r (coeffScale c.q c.F (pred c.q) s)
  let f z := ofJet c (D z T)
  f plus * f minus = f r ^ 2 * f s ^ 2 * (1 - ofJet c (D r X) * ofJet c (D s X))

theorem theta_pair_correct (X T A r s : PTm n) (ht : ThetaPair c X T r s)
    (ha :
      let plus := coeffAdd c.q c.F r s
      let minus := coeffAdd c.q c.F r (coeffScale c.q c.F (pred c.q) s)
      let g z := ofJet c (jetRescale c.q c.F c.R c.S c.N z A)
      g plus * g minus = g r ^ 2 * g s ^ 2) :
    ThetaPair c X (jetMul c.q c.F c.R c.S c.N T A) r s := by
  unfold ThetaPair at ht ⊢
  dsimp only at ht ha ⊢
  simp only [of_jet_rescale_mul]
  rw [mul_mul_mul_comm, ht, ha]
  ring

theorem theta_pair_rescale (X T r s z : PTm n) (ht : ThetaPair c X T r s) :
    let D := jetRescale c.q c.F c.R c.S c.N z
    ThetaPair c (D X) (D T) r s := by
  unfold ThetaPair at ht ⊢
  dsimp only at ht ⊢
  have h := congrArg (jetRescaleHom c z) ht
  simp only [map_mul, map_pow, map_sub, map_one, rescale_jet] at h
  simp only [of_jet_rescale_comm c z] at h
  exact h

#print axioms theta_pair_correct
#print axioms theta_pair_rescale

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
