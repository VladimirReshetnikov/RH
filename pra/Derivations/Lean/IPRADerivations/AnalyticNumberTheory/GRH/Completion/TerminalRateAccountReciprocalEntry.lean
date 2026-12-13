import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountRational
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleExact

/-! Store a nonzero reciprocal in the scalar library. Its signed price holds on every sampling grid and survives every appended block. -/

set_option autoImplicit false
set_option maxHeartbeats 890000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr append append_left append_length append_right)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianEuclideanDistanceName (fraction subst_fraction)
open GaussianRationalMonicReduction (singleton singleton_length singleton_lookup)
open GaussianRationalReciprocal (bound_congr)
open TerminalLatticeSource (observed)
open TerminalGeneratorMultiplier (caps subst_caps)
open TerminalLatticeSample (polynomial witness pool get pool_at samples subst_samples unscaled
  constantRow subst_constantRow constant_value)
open TerminalRateBudget (scale raw)
open TerminalRateCeiling (top bottom)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem append_literal (L tail a m : PTm n) :
    let R := constantRow a m
    let T := append (append L (singleton R)) tail
    Γ ⊢[PRAAx] polynomial T (length L) ≐ R := by
  intro R T
  have unit := singleton_length (Γ := Γ) R
  have hi : Γ ⊢[PRAAx] lt (length L) (length (append L (singleton R))) := by
    ipra_rw [append_length L (singleton R),unit]
    ipra_le! using [lt]
  have j : Γ ⊢[PRAAx] lt (length L) (length T) :=
    lt_of_lt_of_le hi (le_congr (.eqRefl _) (append_length _ tail).eqSymm (le_add_right _ _))
  have remEq := Foundations.FiniteSetExponential.rem_of_lt (Common.pos_of_one_le (Common.one_le_succ _))
    (lt_of_lt_of_le j (le_succ_self _))
  refine (entry_congr (.eqRefl _) remEq).eqTrans ((append_left hi).eqTrans ?_)
  have h : Γ ⊢[PRAAx] lt zero (length (singleton R)) := le_congr (.eqRefl _) unit.eqSymm (le_refl one)
  exact (entry_congr (.eqRefl _) (add_zero _).eqSymm).eqTrans ((append_right h).eqTrans (singleton_lookup R))

theorem fraction_caps (F m u a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] caps (samples F (constantRow (fraction a b) m) m u) m a b := by
  unfold caps
  ipra_enter [hi] with [hb] using [subst_samples,subst_constantRow,subst_fraction]
  have hm := le_trans (Common.one_le_succ _) hi
  let R := constantRow (fraction (Syn.shift a) (Syn.shift b)) (Syn.shift m)
  have eq := (unscaled (observed (Syn.shift F) (Syn.shift m) (Syn.shift u)) R _ _ _
    (TerminalLatticeCyclic.scale_positive (Syn.shift F) R (Syn.shift m)) hi).eqTrans
      ((constant_value _ _ _ hm).eqTrans (read_fraction _ _ hb))
  exact bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded _ _ hb)

section
variable {Γ : List (Fm PTm 1)}

theorem reciprocal_entry (F m L tail u D k j : PTm 1)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le one D) :
    let b := pw (num 4) j
    let C := constantRow (fraction one b) m
    let T := append (append L (singleton C)) tail
    let P := get (pool F m T u) (length L)
    let a := raw k (-ZT.ofNat (D*j))
    Γ ⊢[PRAAx] witness (polynomial T (length L)) m (pred m) ⋏
      caps P m (top (scale D k) a) (bottom (scale D k) a) := by
  intro b C T P a
  have hb : Γ ⊢[PRAAx] le one b := pw_one_le (by ipra_le!) _
  have h : Γ ⊢[PRAAx] polynomial T (length L) ≐ C := append_literal L tail (fraction one b) m
  refine .andI ?_ (caps_of_decay P m D k j hd ?_)
  · unfold witness
    ipra_rw [h] using [RationalGaussianEmbedding.subst_embed, LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry]
    exact fraction_witness one b m (le_refl _) hb hm
  · have row : Γ ⊢[PRAAx] P ≐ samples F C m u := by
      refine (pool_at F m T u (length L)).eqTrans ?_
      change Γ ⊢[PRAAx] samples F (polynomial T (length L)) m u ≐ _
      ipra_rw [h] using [subst_samples]
    ipra_rw [row] using [subst_caps]
    exact fraction_caps F m u one b hb

end

#print axioms reciprocal_entry
#print axioms append_literal
#print axioms fraction_caps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
