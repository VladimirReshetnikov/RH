import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceSigns

/-! Recover both companion guards from integrality of the original
monic coefficient list. Use the same explicit height for all grids. -/

set_option autoImplicit false
set_option maxHeartbeats 390000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (power bound_congr)
open TerminalLatticeMixed (scalarRead rootTests coefficientPacket)
open TerminalLatticeBlocks (ascending ascending_at subst_ascending)
open TerminalCrossScalar (rows row_at subst_rows)
open TerminalEulerQuotient (original subst_original)
open RationalGaussianEmbedding (embed embed_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalSupMetric (denominatorOf)
open RationalArgmin (denominator_positive)
open RationalGaussianEmbedding (scalarOne)
open private integral_of_den_one from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
open GaussianPolynomialMultiplicationMatrix (slot slot_range)
open GaussianRationalReciprocal (bounded_negative)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open TerminalLatticeMixed (scalar weight coefficient)
open FactorVector (lpf_prime' lpf_dvd')

def integers (F m : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  denominatorOf (entry (Syn.shift F) (var 0)) ≐ one)
def size (F m : PTm n) := TerminalLatticeMixed.height (rows F m) m

ipra_subst integers [Syn.shift_subst,Syn.subst_shift]
ipra_subst size [subst_rows]

theorem ascending_integer (F m i : PTm n) (h : Γ ⊢[PRAAx] integers F m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] denominatorOf (entry (ascending F m) i) ≐ one := by
  have k := slot_range m i hi
  ipra_specialize h at (slot m i) as u with [k] using [integers]
  refine .orE (lt_or_le one (denominatorOf (entry (ascending F m) i))) ?_
    (le_antisymm Prf.hyp0 (denominator_positive _))
  ipra_branch large with [u,hi]
  have p := lpf_prime' large
  have z := TerminalWeightedLocal.ordinary _ _ p (integral_of_den_one _ _ p u)
  have a := TerminalLocalCoefficient.transfer _ (ascending_at _ _ _ hi)
    (TerminalWeightedLocal.negate _ _ _ p z)
  exact .botE _ (a.impE (lpf_dvd' large))

theorem entry_size (F m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] bounded (embed (entry F i)) (size F m) one := by
  have h := singleton F m i hi
  have e : Γ ⊢[PRAAx] inst2 weight i (rows F m) ≐ scalar (GaussianPolynomialDeterminantTerms.cell (rows F m) i zero) := by
    ipra_eval [weight,coefficient]
  have r := bounded_radius_mono_one (le_congr e (.eqRefl _) (term_le_sum weight hi))
    (TerminalLatticeMixed.bound _)
  exact bound_congr (embed_congr h) (.eqRefl _) (.eqRefl _) r

theorem packet (F m : PTm n) (h : Γ ⊢[PRAAx] integers F m) :
    Γ ⊢[PRAAx] coefficientPacket (ascending F m) m (size F m) := by
  unfold coefficientPacket
  ipra_enter [hi] with [h]
  ipra_scope i sh Δ shifting [F,m]
  refine .andI (ascending_integer _ _ _ h hi) ?_
  exact bound_congr (negated F' m' i hi).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_negative _ _ _ (le_refl one) (entry_size F' m' _ (slot_range _ _ hi)))

#print axioms packet

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
