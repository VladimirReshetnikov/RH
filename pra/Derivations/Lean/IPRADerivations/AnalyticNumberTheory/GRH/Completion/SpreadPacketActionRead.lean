import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianPermutationSelector
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketActionLift
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianCoisometryComposition
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleProgram

/-! A matrix entry of the actual ambient packet factors through a packet address and a within-class coordinate. The projected sum is canonical, so the extra recoding in a Gaussian permutation product is harmless. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table_lookup)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr)
open GaussianRationalFiniteSum (sum_canonical)
open SpreadTranslatedTable (translate)
open TerminalGeneratorCoordinate (projected subst_projected)
open TerminalLatticeSample (packetValue subst_packetValue packetProgram selected subst_selected)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def block (θ : PTm 1) (y : PTm n) := fstT (sndT (inst1 θ y))

def entry (a u i : PTm n) :=
  let K := fstT (sndT a)
  let G := fstT (sndT (sndT a))
  let X := sndT (sndT (sndT a))
  projected (selected (fstT (fstT a)) u K G X) (fstT (sndT (fstT a)))
    (sndT (sndT (fstT a))) i G X
ipra_subst block
ipra_subst entry

theorem read (P : PTm 3) (θ : PTm 1) (K M d y g t j : PTm n)
    (key : Γ ⊢[PRAAx] block θ y ≐ K)
    (ht : Γ ⊢[PRAAx] lt t M) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] cell (translate (packetProgram P θ) M d g y) t j ≐
      entry (inst1 θ y) (inst3 P (quo t K) j (pairT g y)) (rem t K) := by
  refine (table_lookup (packetProgram P θ) _ _ _ _ _ ht hj).eqTrans ?_
  ipra_eval [inst3,packetProgram,subst_packetValue,subst_inst1]
  change Γ ⊢[PRAAx] entry (inst1 θ y) (inst3 P (quo t (block θ y)) j (pairT g y))
    (rem t (block θ y)) ≐ _
  ipra_rw [key] using [subst_entry,subst_inst3,quo,rem,subst_ap2]

theorem transport (P : PTm 3) (θ : PTm 1) (K M d y g h t i j l : PTm n)
    (key : Γ ⊢[PRAAx] block θ y ≐ K)
    (ht : Γ ⊢[PRAAx] lt t M) (hi : Γ ⊢[PRAAx] lt i M)
    (hj : Γ ⊢[PRAAx] lt j d) (hl : Γ ⊢[PRAAx] lt l d)
    (u : Γ ⊢[PRAAx] inst3 P (quo t K) j (pairT g y) ≐ inst3 P (quo i K) l (pairT h y))
    (v : Γ ⊢[PRAAx] rem t K ≐ rem i K) :
    Γ ⊢[PRAAx] cell (translate (packetProgram P θ) M d g y) t j ≐
      recode (cell (translate (packetProgram P θ) M d h y) i l) := by
  refine (read _ _ _ _ _ _ _ _ _ key ht hj).eqTrans
    (Prf.eqTrans ?_ (recode_congr (read _ _ _ _ _ _ _ _ _ key hi hl)).eqSymm)
  ipra_rw [u,v] using [subst_entry]
  exact (recode_eq _ (sum_canonical _ _ _)).eqSymm

#print axioms read
#print axioms transport

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketAction
