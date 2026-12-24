import IPRADerivations.Algebra.FiniteAlgebra.CyclicCorrelation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedPairing
import IPRADerivations.Core.SumLemmas

/-! # Cauchy–Schwarz for constant coefficients of cyclic products

The constant coefficient of X*Y is the dot product of the two
coefficient vectors. Both diagonal coefficients are nonnegative,
even if the input codes have not been normalized. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Algebra.FiniteAlgebra

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.RationalResidueCorrelation (entries entries_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr)
open LeanProofs.IPRA.PairedSum (fstB sndB inst2_fstB inst2_sndB)
open CyclicRing (times)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalFiniteSum (sum)
open RationalGaussianEmbedding (scalarZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N : PTm n}

private theorem product_readout {a b : PTm 2} {x X Y : PTm n} (hn : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] Fm.all (inst2 a (var 0) (Syn.shift x) ≐ entry (Syn.shift X) (var 0)))
    (hb : Γ ⊢[PRAAx] Fm.all (inst2 b (var 0) (Syn.shift x) ≐ entry (Syn.shift Y) (var 0))) :
    Γ ⊢[PRAAx] sum (multiply a b) N x ≐ entry (times N (cyclicConjugate N X) Y) zero := by
  refine cyclic_product_zero_of_entries (multiply a b) X Y x hn ?_
  ipra_enter [_hi]
  unfold inst2
  rw [subst_multiply]
  exact multiply_congr ha.allOpen.wk hb.allOpen.wk

theorem cyclic_cauchy (X Y : PTm n) (hn : Γ ⊢[PRAAx] le one N) :
    let A := entry (times N (cyclicConjugate N X) X) zero
    let B := entry (times N (cyclicConjugate N Y) Y) zero
    let C := entry (times N (cyclicConjugate N X) Y) zero
    Γ ⊢[PRAAx] rationalLE scalarZero A ⋏ rationalLE scalarZero B ⋏
      rationalLE (multiply C C) (multiply A B) := by
  intro A B C
  have hx : Γ ⊢[PRAAx] Fm.all (inst2 (fstB entries) (var 0) (Syn.shift (pairT X Y)) ≐
      entry (Syn.shift X) (var 0)) := by
    ipra_enter using [subst_pairT]
    rw [inst2_fstB,entries_at]
    exact entry_congr (fst_pair _ _) (.eqRefl _)
  have hy : Γ ⊢[PRAAx] Fm.all (inst2 (sndB entries) (var 0) (Syn.shift (pairT X Y)) ≐
      entry (Syn.shift Y) (var 0)) := by
    ipra_enter using [subst_pairT]
    rw [inst2_sndB,entries_at]
    exact entry_congr (snd_pair _ _) (.eqRefl _)
  have xx := product_readout hn hx hx
  have yy := product_readout hn hy hy
  have xy := product_readout hn hx hy
  have h := RationalSignedPairing.cauchy (Γ := Γ) (fstB entries) (sndB entries) N (pairT X Y)
  exact .andI (rationalLE_congr (.eqRefl _) xx h.andE₁) (.andI
    (rationalLE_congr (.eqRefl _) yy h.andE₂.andE₁)
    (rationalLE_congr (multiply_congr xy xy) (multiply_congr xx yy) h.andE₂.andE₂))

theorem cyclic_square_nonnegative (X : PTm n) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] rationalLE scalarZero (entry (times N (cyclicConjugate N X) X) zero) :=
  (cyclic_cauchy X X hn).andE₁

#print axioms cyclic_cauchy
#print axioms cyclic_square_nonnegative

end LeanProofs.IPRA.Algebra.FiniteAlgebra
