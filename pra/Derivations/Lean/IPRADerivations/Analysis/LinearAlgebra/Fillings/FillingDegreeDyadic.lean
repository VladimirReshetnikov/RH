import IPRADerivations.Analysis.LinearAlgebra.Fillings.FillingCountDyadic
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingPairedLabels
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingRadix

/-! # Dyadic bounds for powers of the diagram degree

The degree used by the polynomial compiler is the sum of the column
heights. If each box contributes a factor at most 2^b, the whole
product costs at most b·N·d bits for d columns of height at most N. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.FillingCountBound

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis.Short (heights)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDiagramRadix (diagramDegree)
open LeanProofs.IPRA.Foundations.DyadicGain (amplitude_absorb)
open GaussianFillingAction (paired subst_paired paired_height)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalFillingProductAction (subst_height)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianFillingBlocks (diagram diagram_heights)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d N q a b : PTm n}

theorem degree_dyadic_of_cap (h : Γ ⊢[PRAAx] heights D d N)
    (cap : Γ ⊢[PRAAx] le a (pw two b)) :
    Γ ⊢[PRAAx] le (pw a (diagramDegree D d)) (pw two (b*N*d)) := by
  refine le_trans (pw_le_pw _ cap) ?_
  ipra_rw [pw_pow,mul_assoc b N d]
  exact pw_le_pw_exp Common.one_le_two (mul_le_mul_left b (total_height_le h))

theorem degree_dyadic (h : Γ ⊢[PRAAx] heights D d q) :
    Γ ⊢[PRAAx] le (pw q (diagramDegree D d)) (pw two (q*q*d)) :=
  degree_dyadic_of_cap h (amplitude_absorb q)

theorem heights_mono (h : Γ ⊢[PRAAx] heights D d N) (hN : Γ ⊢[PRAAx] le N q) :
    Γ ⊢[PRAAx] heights D d q := by
  unfold heights
  ipra_enter [hi] with [hN]
  exact le_trans (h.allOpen.wk.impE hi) hN

theorem paired_heights (g : PTm 2) (R y : PTm n) (h : Γ ⊢[PRAAx] heights D d q) :
    Γ ⊢[PRAAx] heights (paired g D d R y) d q := by
  unfold heights
  ipra_enter [hi] using [subst_paired,subst_height,subst_entry]
  exact le_congr (paired_height g _ _ hi).eqSymm (.eqRefl _) (h.allOpen.wk.impE hi)

theorem diagram_heights_at_dimension (g : PTm 2) (f W N q x : PTm n) (hN : Γ ⊢[PRAAx] le N q) :
    Γ ⊢[PRAAx] heights (diagram g f W N q x) (f*W) q :=
  heights_mono (diagram_heights g f W N q x) hN

theorem diagram_degree_dyadic (g : PTm 2) (f W N q x : PTm n) (hN : Γ ⊢[PRAAx] le N q) :
    Γ ⊢[PRAAx] le (pw q (diagramDegree (diagram g f W N q x) (f*W))) (pw two (q*q*(f*W))) :=
  degree_dyadic (diagram_heights_at_dimension g f W N q x hN)

#print axioms degree_dyadic_of_cap
#print axioms degree_dyadic
#print axioms heights_mono
#print axioms paired_heights
#print axioms diagram_heights_at_dimension
#print axioms diagram_degree_dyadic

end LeanProofs.IPRA.Analysis.FillingCountBound
