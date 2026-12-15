import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleInverse

/-! Remove the zero-cell mask from a sample scalar. The inverse is
shared across all samples. It is only used for cancellation on a
nonzero cell, where its denominator is provably positive. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Foundations.SequenceProducts
open LeanProofs.IPRA.Foundations.PowerBlocks
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalArithmetic (multiply subst_multiply select_zero select_one)
open RationalAlgebra (multiply_congr)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalIntegerNormalization (normalize subst_normalize normalize_preserves_value)
open RationalNormalForm (normalize_well_formed wellFormed subst_wellFormed)
open RationalRepresentations (represents_multiply)
open RationalGaussianEmbedding (scalarOne)
open RationalAlgebra (multiply_associative)
open TerminalJetExponential (divisor divisor_positive subst_divisor)
open RationalArithmetic (multiply_guard)
open Primes (prime)
variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverseFactor (p V D b : PTm n) :=
  let i := powerLength b
  let J := powerIndices b
  let t := powerExtra b
  let z := pw p (powerWhole p V D J (powerGrades b) i t) *
    entryProduct (blockMap blockProduct p J (powerValues b) i) i
  normalize (ZT.ofNat (divisor p i)) z
ipra_subst inverseFactor [subst_normalize,ZT.subst_ofNat]

theorem routed_scalar (p V D I W N A J B m R k r i t Y G Z C U v b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hy : Γ ⊢[PRAAx] Y ≐ spotVectors p N J m R k i t G Z C U)
    (hv : Γ ⊢[PRAAx] v ≐ routedPack p V D I W N A J B m R k r i t Y)
    (hb : Γ ⊢[PRAAx] b ≐ sharedCell p V D I N J m R k i t G Z C)
    (e : Γ ⊢[PRAAx] xiCell p D I W N A J B m R k r i t ≐ powerTerm p V D v) :
    Γ ⊢[PRAAx] powerScalar v ≐ multiply (xiCell p D I W N A J B m R k r i t)
      (inverseFactor p V D b) := by
  ipra_cases (eq_or_ne (xiCell p D I W N A J B m R k r i t) scalarZero)
    as [z,nz] with [hp,hy,hv,hb,e]
  · have h := hv.eqTrans (select_one _ _ _ (eqb_of_eq z))
    ipra_rw [h,z] using [subst_powerScalar,subst_multiply]
    exact (pack_scalar _ _ _ _ _ _).eqTrans (multiply_zero_left _).eqSymm
  have h := hv.eqTrans (select_zero _ _ _ (eqb_of_ne nz))
  let Δ := neg (xiCell p D I W N A J B m R k r i t ≐ scalarZero) :: Γ
  have key : Δ ⊢[PRAAx] recordKey v ≐ b := by
    ipra_rw [h] using [subst_recordKey]
    exact (erased_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hy).eqTrans hb.eqSymm
  have factor : Δ ⊢[PRAAx] blendFactor p V D v ≐ blendFactor p V D b := by
    ipra_rw [key.eqSymm] using [subst_blendFactor]
    exact (key_factor _ _ _ _).eqSymm
  have form : Δ ⊢[PRAAx] wellFormed (powerScalar v) := by
    ipra_rw [h] using [subst_wellFormed,subst_powerScalar]
    unfold livePack seriesPack
    ipra_rw [pack_scalar] using [subst_wellFormed]
    exact multiply_guard _ _
  exact sample_cancel _ _ _ _ (divisor_positive p (powerLength b) hp) form
    (e.eqTrans (multiply_congr (.eqRefl _) factor)) nz

#print axioms routed_scalar

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
