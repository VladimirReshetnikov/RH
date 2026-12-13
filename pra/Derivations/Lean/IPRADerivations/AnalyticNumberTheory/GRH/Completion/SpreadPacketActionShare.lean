import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionAmbient
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLevelEnergy
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadInducedAction

/-! For a stable level projection the discarded energy is constant across translates. The trace of the projection and its complement are never compared to the ambient dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRealArithmetic (positive_congr)
open GaussianRationalRightMapRank (rightMap)
open SpreadTranslatedUnitary (isometry action step moved_gram subst_step)
open SpreadTranslatedTable (translate)
open SpreadMatrixCompression (energy)
open SpreadMatrixTrace (same chain flip post pre assoc trace_eq)
open SpreadInducedAction (commutes stable subst_commutes)
open SpreadGramError (sub_congr removed removed_energy)
open SpreadProjectionPairing (orthogonal)
open SpreadLevelScale (share)
open HeckeColengthFiniteInvolution (boundedLeftInverse subst_boundedLeftInverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem projected (P U X Y M d : PTm n)
    (c : Γ ⊢[PRAAx] commutes U P M)
    (a : Γ ⊢[PRAAx] same X (rightMap U Y M M d) M d) :
    Γ ⊢[PRAAx] same (rightMap P X M M d) (rightMap U (rightMap P Y M M d) M M d) M d :=
  chain (pre P M a) (chain (flip (assoc P U Y M M M d))
    (chain (post Y d (flip c)) (assoc U P Y M M M d)))

theorem removed_equal (P U X Y M d : PTm n)
    (o : Γ ⊢[PRAAx] orthogonal P M)
    (u : Γ ⊢[PRAAx] isometry U M) (c : Γ ⊢[PRAAx] commutes U P M)
    (a : Γ ⊢[PRAAx] same X (rightMap U Y M M d) M d) :
    Γ ⊢[PRAAx] energy (removed P X M d) M d ≐ energy (removed P Y M d) M d := by
  have v := trace_eq (moved_gram _ _ _ _ _ u a)
  have w := trace_eq (moved_gram _ _ _ _ _ u (projected _ _ _ _ _ _ c a))
  exact (removed_energy _ _ _ _ o).eqTrans ((sub_congr v w).eqTrans
    (removed_energy _ _ _ _ o).eqSymm)

theorem share_at (S : PTm 3) (p q U : PTm 2) (P G M d y g : PTm n)
    (o : Γ ⊢[PRAAx] orthogonal P M)
    (a : Γ ⊢[PRAAx] action S p q U G M d y)
    (c : Γ ⊢[PRAAx] stable U P G M y)
    (h : Γ ⊢[PRAAx] share (removed P (translate S M d zero y) M d) M d)
    (hg : Γ ⊢[PRAAx] lt g G) :
    Γ ⊢[PRAAx] share (removed P (translate S M d g y) M d) M d := by
  have v : Γ ⊢[PRAAx] boundedLeftInverse p q G (pairT g y) ⋏ step S p U G M d g y := by
    ipra_elim a at g with [hg] using [action,subst_step,subst_boundedLeftInverse]
  have w : Γ ⊢[PRAAx] commutes (inst2 U g y) P M := by
    ipra_elim c at g with [hg] using [stable,subst_commutes]
  have b := removed_equal _ _ _ _ _ _ o v.andE₂.andE₁ w v.andE₂.andE₂.andE₁
  exact positive_congr (sub_congr (.eqRefl _) b.eqSymm) h

#print axioms projected
#print axioms removed_equal
#print axioms share_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction
