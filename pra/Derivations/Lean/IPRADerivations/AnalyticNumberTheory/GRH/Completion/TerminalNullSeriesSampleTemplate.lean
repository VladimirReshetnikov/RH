import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesBlendMatch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesEntries

/-! An erased cell is independent of the chosen sample. Only the
indices, grades, pairings and assigned charges enter its fraction. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalArithmetic (multiply subst_multiply select_zero select_one)
open RationalAlgebra (multiply_congr)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem erased_pack (J i G Z t b : PTm n) :
    Γ ⊢[PRAAx] recordKey (packPower J i G Z t b) ≐ packPower J i G Z t scalarZero := by
  unfold recordKey reweight
  ipra_rw [pack_indices,pack_length,pack_grades,pack_values,pack_extra] using [subst_packPower]

def sharedPack (p V D I J i G Z C : PTm n) :=
  packPower J i (endList p J zero G i) (endList p J one Z i)
    (seriesExtra V D I G i (TerminalFillingKronecker.totalDegree C i)) scalarZero
ipra_subst sharedPack [TerminalFillingKronecker.totalDegree]

theorem erased_series (p V D I J G Z C U i b : PTm n) :
    Γ ⊢[PRAAx] recordKey (seriesPack p V D I J G Z C U i b) ≐ sharedPack p V D I J i G Z C :=
  erased_pack _ _ _ _ _ _

def sharedCell (p V D I N J m R k i t G Z C : PTm n) :=
  sharedPack p V D I (cellIndices p N J m R i t) i (spotVector p N J m R k i t G)
    (spotVector p N J m R k i t Z) (spotVector p N J m R k i t C)
ipra_subst sharedCell

theorem erased_live (p V D I W N A J B m R k i t Y G Z C U : PTm n)
    (hy : Γ ⊢[PRAAx] Y ≐ spotVectors p N J m R k i t G Z C U) :
    Γ ⊢[PRAAx] recordKey (livePack p V D I W N A J B m R k i t Y) ≐
      sharedCell p V D I N J m R k i t G Z C := by
  refine (erased_series _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  have a := (congrFst hy).eqTrans (fst_pair _ _)
  have b := (congrSnd hy).eqTrans (snd_pair _ _)
  ipra_rw [(congrFst a).eqTrans (fst_pair _ _),(congrSnd a).eqTrans (snd_pair _ _),
    (congrFst b).eqTrans (fst_pair _ _)] using [subst_sharedPack]

#print axioms erased_pack
#print axioms erased_series
#print axioms erased_live

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
