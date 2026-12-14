import IPRADerivations.Algebra.DividedPowers.OrdinaryRatio
import IPRADerivations.Algebra.DividedPowers.OrdinaryDilationWitness

/-! # Recognize an exact rescaling identity by its ratio

For a principal series T, dilation of the normalized quotient
is equivalent to the exact rescaling equation with some finite
witness W. Both implications refer to the actual unnormalized
codes for the input and the output of the programs. -/

set_option autoImplicit false
set_option maxHeartbeats 1070000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

variable [ModularCoefficients] {c : TableContext Γ} {T : PTm n}

theorem theta_ratio_dilation_iff (p z j : PTm n) (ht : Principal c T) (hn : Γ ⊢[PRAAx] le one c.N) :
    IsDilation c p (ofJet c (thetaRatio c.q c.F c.R c.S c.N T z j)) ↔
    ∃ W : PTm n, Γ ⊢[PRAAx] jetRescale c.q c.F c.R c.S c.N z T ≐
      jetMul c.q c.F c.R c.S c.N (jetPower c.q c.F c.R c.S c.N T j)
        (jetDilation c.q c.F c.N p W) := by
  let H := thetaRatio c.q c.F c.R c.S c.N T z j
  constructor
  · intro hit
    have hu := ht.theta_ratio z j hn
    obtain ⟨W, eq⟩ := hit.witness hu
    refine ⟨W, Prf.eqTrans ?_ (jet_mul_congr _ _ _ _ _ (.eqRefl _) eq.eqSymm)⟩
    refine of_jet_exact c (ht.rescale z hn).reduced ((ht.power j hn).mul hu hn).reduced ?_
    exact (theta_ratio_mul z j ht).symm.trans (_root_.mul_comm _ _)
  · rintro ⟨W, eq⟩
    have h : ofJet c H = ofJet c (jetDilation c.q c.F c.N p W) :=
      weight_ratio_of_mul j ht (of_jet_congr c eq)
    exact ⟨W, h.symm⟩

#print axioms theta_ratio_dilation_iff

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
