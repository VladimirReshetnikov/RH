import IPRADerivations.Analysis.Polynomials.Products.RationalUnitContent
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalDividedPowers
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUnitFrame

/-! The two coefficients in the degree-one dictionary give global
multiplier one at both packets, including when the auxiliary band is
empty. The conclusion is independent of the choice of dictionary map. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length append_length entry_congr
  entry_at_end entry_length_one stored_at stores subst_append)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMonicReduction (singleton singleton_length singleton_lookup subst_singleton)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalAddressMap (decoderList)
open RationalAddressScale (binaryList binary_decoder content_binary)
open RationalAlgebra (multiply_congr)
open RationalDividedPowers (one_squared)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalMatrixAlgebra (identityMat)
open RationalMatrixValuation (binaryEntry binaryMatrix binaryRow subst_binaryEntry globalScale_identity)
open RationalPolynomialBuffersGaussianEmbedding (pad_length pad_lookup pad_coefficient_after)
open TerminalTraceGram (Data)

namespace TerminalLatticeSample

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst unitList [subst_append,subst_singleton,subst_constantRow,subst_scalarZero,subst_scalarOne]

theorem unit_length : Γ ⊢[PRAAx] length (unitList : PTm n) ≐ two :=
  (append_length _ _).eqTrans
    ((congrAdd (singleton_length _) (singleton_length _)).eqTrans (by ipra_ring))

private theorem degree_one_at (q j : PTm n) :
    Γ ⊢[PRAAx] entry (constantRow q one) j ≐ q := by
  have len : Γ ⊢[PRAAx] pred one + length (singleton q) ≐ one :=
    (congrAdd (pred_succ _) (singleton_length _)).eqTrans (zero_add _)
  refine (entry_length_one j ((pad_length _ _).eqTrans len)).eqTrans ?_
  have lo : Γ ⊢[PRAAx] le (pred one) zero :=
    le_congr (pred_succ zero).eqSymm (.eqRefl _) (le_refl _)
  refine (pad_lookup _ _ _ (le_congr (.eqRefl _) len.eqSymm (le_refl one))).eqTrans
    ((pad_coefficient_after _ _ _ lo).eqTrans ?_)
  exact (entry_congr (.eqRefl _) (zero_le _)).eqTrans (singleton_lookup _)

private theorem unit_read {i q : PTm n} (j : PTm n)
    (h : Γ ⊢[PRAAx] stores unitList i (singleton (constantRow q one))) :
    Γ ⊢[PRAAx] cell unitList i j ≐ q := by
  have e := stored_at h (le_congr (.eqRefl _) (singleton_length _).eqSymm (le_refl one))
  exact (entry_congr ((entry_congr (.eqRefl _) (add_zero _).eqSymm).eqTrans
    (e.eqTrans (singleton_lookup _))) (.eqRefl _)).eqTrans (degree_one_at _ _)

theorem unit_cell_binary (i j : PTm n) :
    Γ ⊢[PRAAx] binaryEntry (cell unitList i j) := by
  ipra_cases zero_or_succ i as [z,pos]
  · exact .orI₁ ((entry_congr (entry_congr (.eqRefl _) z) (.eqRefl _)).eqTrans
      (unit_read j unit_entries.andE₁))
  · have e : (i ≐ succ (pred i)) :: Γ ⊢[PRAAx] entry unitList i ≐ entry unitList one :=
      entry_at_end (le_congr unit_length.eqSymm (.eqRefl _)
        (Order.succ_le_succ (Common.one_le_of_pos pos)))
        (le_congr unit_length.eqSymm (.eqRefl _) (le_refl two))
    exact .orI₂ ((entry_congr e (.eqRefl _)).eqTrans (unit_read j unit_entries.andE₂))

theorem binary_unitList : Γ ⊢[PRAAx] binaryList (unitList : PTm n) one := by
  refine .andI (le_congr (.eqRefl _) unit_length.eqSymm Common.one_le_two) ?_
  unfold binaryMatrix binaryRow
  ipra_enter [_hi,_hj] using [subst_cell,subst_binaryEntry,subst_unitList]
  exact unit_cell_binary _ _

theorem binary_unitDecoder :
    Γ ⊢[PRAAx] binaryList (decoderList (unitList : PTm n)) one :=
  binary_decoder binary_unitList

theorem binary_extra {L m : PTm n} (P c k G r N : PTm n)
    (h : Γ ⊢[PRAAx] binaryList L m) :
    Γ ⊢[PRAAx] extraScale L m P c N k G r (identityMat N) N ≐ scalarOne :=
  (multiply_congr (globalScale_identity N) ((multiply_congr
    (content_binary _ _ _ _ _ h) (content_binary _ _ _ _ _ h)).eqTrans one_squared)).eqTrans one_squared

end TerminalLatticeSample

open TerminalLatticeSample (unitList binary_unitDecoder binary_extra)

namespace TerminalIndexStack.BasisExponents

variable {Γ : List (Fm PTm 1)}

theorem gamma_binary (a : Data 1) (L r : PTm 1) (h : Γ ⊢[PRAAx] binaryList L a.degree)
    (id : a.filling = identityMat a.coordinates) (sq : a.rows = a.coordinates) :
    Γ ⊢[PRAAx] gammaScale a L r ≐ scalarOne := by
  simp only [gammaScale,id,sq]
  exact (multiply_congr (binary_extra _ _ _ _ _ _ h)
    (binary_extra _ _ _ _ _ _ h)).eqTrans one_squared

end TerminalIndexStack.BasisExponents

namespace SpreadRamifiedIndex.RegularWitness

variable {Γ : List (Fm PTm 1)} (w : RegularWitness) (S : Inputs) (t D : PTm 1)

theorem unit_gamma :
    let a := w.padded S t D
    let z := a.withLinearField.mirrorSeed S t D (a.linearMap S t D)
    Γ ⊢[PRAAx] z.gammaAmount S t D ≐ scalarOne := by
  intro a z
  exact TerminalIndexStack.BasisExponents.gamma_binary z.orbit.profile z.orbit.frame.cut
    (z.orbit.selectedRank S t D) binary_unitDecoder rfl rfl

#print axioms unit_gamma

end SpreadRamifiedIndex.RegularWitness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
