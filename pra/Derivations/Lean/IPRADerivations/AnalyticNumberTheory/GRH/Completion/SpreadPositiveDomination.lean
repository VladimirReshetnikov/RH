import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPositiveDistance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPositiveInteger

/-! The identity coefficient bounds every translate coefficient.
The two diagonal products agree by unitarity of the action. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveInteger

open_ipra
open SpreadGramEntries (Coordinates)
open SpreadTranslatedUnitary (action recorded gram_at)
open SpreadTranslatedTable (translate)
open SpreadPositiveGram (dot)
open SpreadPositiveVector (columns payload vector_at)
open SpreadPositiveWeight (coefficient coefficient_read)
open SpreadPositiveType (crossGram pairing_eq)
open SpreadMatrixCompression (energy energy_eq)
open SpreadRealTrace (change_read)
open SpreadPairingFlat (real_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (C : Coordinates) (T : PTm 3) (G L d y R : PTm n)
  (panel : Γ ⊢[PRAAx] recorded C T G L d y R)
  (hL : Γ ⊢[PRAAx] le one L) (hd : Γ ⊢[PRAAx] le one d)

include panel hL hd

private theorem read (g h t : PTm n)
    (hg : Γ ⊢[PRAAx] lt g G) (hh : Γ ⊢[PRAAx] lt h G) (ht : Γ ⊢[PRAAx] lt t G)
    (eq : Γ ⊢[PRAAx] energy (crossGram (translate T L d g y) (translate T L d h y) L d) d d ≐
      SpreadPositiveType.weight T L d t y) :
    let z := payload L d (pairT zero y)
    Γ ⊢[PRAAx] ZT.eq (dot (columns C) (columns C) (L*L+L*L) g h z z)
      (ZT.ofNat (inst2 (coefficient C) t y)) := by
  unfold recorded at panel
  ipra_rcases panel as ⟨size,target,width,hR,p⟩
  have j := real_product _ _ _ _ _ _ _ _ _ hL (Common.one_le_mul _ _ hR hR)
    (vector_at C T G L d g _ y R p hL hR hg)
    (vector_at C T G L d h _ y R p hL hR hh)
  exact unique _ _ _ _ (change_read ((pairing_eq _ _ _ _).eqTrans eq) rfl j)
    (coefficient_read C T G L d y R _ size target width hR p hd ht)

theorem dominated (p inv U : PTm 2) (s : PTm n)
    (a : Γ ⊢[PRAAx] action T p inv U G L d y)
    (hs : Γ ⊢[PRAAx] lt s G) :
    Γ ⊢[PRAAx] le (inst2 (coefficient C) s y) (inst2 (coefficient C) zero y) := by
  have hz : Γ ⊢[PRAAx] lt zero G := le_congr (.eqRefl _) panel.andE₁ (Common.one_le_succ _)
  exact SpreadPositiveGram.dominated (columns C) _ _ _ _ _ _
    (read C T G L d y R panel hL hd zero zero zero hz hz hz (.eqRefl _))
    (read C T G L d y R panel hL hd s s zero hs hs hz
      (energy_eq (gram_at T p inv U G L d y s a hs)))
    (read C T G L d y R panel hL hd zero s s hz hs hs (.eqRefl _))

#print axioms dominated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPositiveInteger
