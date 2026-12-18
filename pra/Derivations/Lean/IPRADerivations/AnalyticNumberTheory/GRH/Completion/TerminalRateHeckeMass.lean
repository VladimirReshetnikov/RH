import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeMass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeHeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountCofinal

/-! # The scheduled mesh covers the original volume charges

At each embedding, the blend adds the volume entry to the index and
gamma contributions. The two signs are accumulated separately, so the
mesh chosen for the corrected table also covers the unsigned volume mass.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open TerminalGainCopies (copies)
open TerminalGainWeight (size size_fees_le size_net)
open TerminalLocalHeight (Chart)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateAccount (demand schedule)
open TerminalRateClearing (denominator)
open TerminalSourceGain (copiesAt)

variable {Γ : List (Fm PTm 1)}

theorem volume_mass (z : Chart) (o : SourceData) (r K : PTm 1) :
    let N := z.extent o
    Γ ⊢[PRAAx] le (K*(num 10+num 4*size (volumeRow z) N (var 0))) (demand z o r K) := by
  intro N
  let I := copies z.index two
  let G := copies z.gamma (TerminalEmbeddingCost.lift z.auxiliary)
  have h : Γ ⊢[PRAAx] le (size (volumeRow z) N (var 0)) (size z.combined N (var 0)) :=
    le_trans (size_fees_le I z.volume one z.degree N (var 0))
      (size_fees_le G (I+z.volume) one z.degree N (var 0))
  have e := size_net (Γ := Γ) (copiesAt o r) z.combined z.clearing N (var 0)
  exact le_congr (mul_comm _ _) (.eqRefl _) (mul_le_mul_right K
    (add_le_add_left _ (mul_le_mul_left _ (le_trans h
      (le_congr (.eqRefl _) e.eqSymm (le_add_left _ _))))))

theorem scheduled_mass (s : Inputs) (x t B p I r : PTm 1) (z : Chart) :
    let o := data s x t B p
    let K := denominator s x t B
    let N := z.extent o
    let c := schedule s x t B p I r z
    Γ ⊢[PRAAx] le (K*(num 10+num 4*size (volumeRow z) N (var 0))) c.mesh ⋏
      le (c.mesh*N) c.horizon := by
  intro o K N c
  let A := demand z o r K
  have early : Γ ⊢[PRAAx] le (succ A) c.mesh :=
    le_trans (le_add_left _ _) (le_add_right _ _)
  exact .andI (le_trans (volume_mass z o r K) (le_trans (le_succ_self A) early))
    (le_trans (mul_le_mul_left c.mesh (le_add_left _ _)) (le_add_right _ _))

#print axioms volume_mass
#print axioms scheduled_mass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
