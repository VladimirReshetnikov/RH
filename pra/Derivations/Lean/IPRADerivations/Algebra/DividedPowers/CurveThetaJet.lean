import IPRADerivations.Algebra.DividedPowers.CurveThetaGaussian
import IPRADerivations.Algebra.DividedPowers.WeightedThetaQuotient

/-! # The corrected theta quotient on ordinary curve jets

Replace the two weighted history columns by any equal jet codes.
The Gaussian correction remains a weighted table. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence)
open Coefficients TableRing

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

theorem theta_jet_congr (z k m P Z : PTm n) {x t X T : PTm n}
    (hX : Γ ⊢[PRAAx] x ≐ X) (hT : Γ ⊢[PRAAx] t ≐ T)
    (h : let J := ofJet c
         J (jetRescale c.q c.F c.R c.S c.N z t) = J (jetPower c.q c.F c.R c.S c.N t k) * J Z *
           J (evalJet c.q c.F c.R c.S m c.N x P)) :
    let J := ofJet c
    J (jetRescale c.q c.F c.R c.S c.N z T) = J (jetPower c.q c.F c.R c.S c.N T k) * J Z *
      J (evalJet c.q c.F c.R c.S m c.N X P) := by
  dsimp only
  rw [of_jet_congr c (jet_rescale_congr _ _ _ _ _ (.eqRefl _) hT.eqSymm),
    of_jet_congr c (jet_power_congr _ _ _ _ _ hT.eqSymm (.eqRefl _)),
    of_jet_congr c (eval_jet_congr _ _ _ _ _ _ hX.eqSymm (.eqRefl _))]
  exact h

variable [ModularCoefficients]

theorem curve_theta_jet (w : PTm 2) (t₀ a b z k m P e X T : PTm n)
    (hw : Γ ⊢[PRAAx] inst2 w zero t₀ ≐ one)
    (hm : Γ ⊢[PRAAx] weightsMultiplicative w c.q c.F c.R c.S (succ c.N) t₀)
    (hX : let H := curveHistory c.q c.F c.R c.S a b c.N
          Γ ⊢[PRAAx] jetWeights w c.q c.F (succ c.N) t₀ (sequence readX (succ c.N) H) ≐ X)
    (hT : let H := curveHistory c.q c.F c.R c.S a b c.N
          Γ ⊢[PRAAx] jetWeights w c.q c.F (succ c.N) t₀ (sequence readT (succ c.N) H) ≐ T)
    (hP : Γ ⊢[PRAAx] entry P zero ≐ coeffUnit c.q c.F c.R c.S)
    (test : curveThetaTest c a b z k m P (ofTable c (jetConst c.q c.F c.N e))) :
    let M := succ c.N
    let W := jetWeights w c.q c.F M t₀
    let J := ofJet (atLength c M)
    J (jetRescale c.q c.F c.R c.S M z T) = J (jetPower c.q c.F c.R c.S M T k) *
      J (W (gaussian c.q c.F c.R c.S M e)) * J (evalJet c.q c.F c.R c.S (succ (succ m)) M X P) := by
  intro M W J
  let H := curveHistory c.q c.F c.R c.S a b c.N
  let Z := gaussian c.q c.F c.R c.S M e
  exact theta_jet_congr (atLength c M) z k (succ (succ m)) P (W Z) hX hT
    (weighted_theta_quotient c w t₀ (sequence readX M H) (sequence readT M H) Z z P k
      (succ (succ m)) hw hm (curve_theta_gaussian c a b z k m P e hP test))

#print axioms theta_jet_congr
#print axioms curve_theta_jet

end LeanProofs.IPRA.Algebra.DividedPowers.OrdinaryRing
