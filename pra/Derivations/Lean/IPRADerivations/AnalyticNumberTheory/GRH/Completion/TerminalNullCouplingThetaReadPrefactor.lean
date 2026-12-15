import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedTag
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaJetReadModels
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaBoxTail

/-! Sum the exact tag identity over all prefactor words at one selected ordered coupling product. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Algebra
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.BlockedSum (offset_block_at block_body_at)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open MinorSubst (degreeWord volume)
open Primes (prime)

local notation "C" => LeanProofs.IPRA.Foundations.BlockedSum.blockBody

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M : PRAModel} {y : M.V}

/-- The domain of the normalized evaluation at a fixed word and coordinate. -/
structure ReadBounds (a : FamilyNetwork 1) (Ω : Set (Fm PTm 1)) (b d F R j l : PTm 1) : Prop where
  hp : prime a.p ∈ Ω
  perm : a.permutation ∈ Ω
  hq : le two (pw a.p (d+d)) ∈ Ω
  hF : le one F ∈ Ω
  hR : lt R (pw (pw a.p (d+d)) F) ∈ Ω
  wj : degreeWord d (volume a.Q b a.m) j d ∈ Ω
  hl : lt l F ∈ Ω

variable {a : FamilyNetwork 1} {b d F R j l : PTm 1}

theorem read_modulus (h : ReadBounds a (theory M y) b d F R j l) :
    le one (pw a.p (d+d)) ∈ theory M y :=
  close (maximal M y) (prepend h.hq (by simp [Uses] : Uses (theory M y) []))
    (le_trans Common.one_le_two Prf.hyp0)

theorem read_index (h : ReadBounds a (theory M y) b d F R j l) :
    let U := volume a.Q b a.m
    lt (FiniteSeries.wordIndex d U j d) (wordLength d U) ∈ theory M y :=
  close (maximal M y) (prepend h.wj (by simp [Uses] : Uses (theory M y) []))
    (word_index_lt _ _ _ _ Prf.hyp0 (le_refl _))

theorem read_offset_block (g : PTm 2) (q W x i j : PTm 1) {Z : PTm 1}
    (read : (Z ≐ rem (ap2 (sumF (offB g)) W (pairT (W*(i+j)) x)) q) ∈ theory M y) :
    (Z ≐ rem (inst2 (offB (C g)) j (pairT i (pairT W x))) q) ∈ theory M y :=
  close (maximal M y) (prepend read (by simp [Uses] : Uses (theory M y) []))
    (Prf.hyp0.eqTrans (congrAp2 remF (offset_block_at _ _ _ _ _).eqSymm (.eqRefl q)))

variable (a : FamilyNetwork 1) (b D d F R S X V W Λ j l : PTm 1)
    (gen : Generated M y) (h : ReadBounds a (theory M y) b d F R j l)

include gen h

theorem read_prefactor (L J E : PTm 1)
    (hL : lt L (succ (quo d two)) ∈ theory M y) (hJ : lt J (pw d L) ∈ theory M y)
    (hE : lt E (pw a.r L) ∈ theory M y) :
    let q := pw a.p (d+d)
    let U := volume a.Q b a.m
    let N := wordLength d U
    let H := degreeFactor q F R S X V D d
    let t := FiniteSeries.wordIndex d U j d
    let P := wordTable d U q F W
    let Y := xiProduct a.p d a.Q b a.m a.edges a.forward Λ q F R S a.r L J E
    let T := jetPiece a.p (d+d) F R S X d N L Y
    let g := boxBody a b D d F R S X V W Λ j l
    let x := pairT j (var 0)
    let w := span d U
    let e := span a.r d
    let s := span d d
    (jetRead q F R S H t l (jetMul q F R S N P T) ≐
      rem (inst2 (offB (C g)) E (pairT (e*(s*L+J)) (pairT w x))) q) ∈ theory M y := by
  intro q U N H t P Y T g x w e s
  have nil : Uses (theory M y) [] := by simp [Uses]
  have pos := read_modulus h
  have step := close (maximal M y) (prepend pos nil)
    (word_table_mul_sum d U q F R S W T Prf.hyp0)
  refine model_read_of_eq q F R S H t l step ?_
  refine read_offset_block g q w x (e*(s*L+J)) E ?_
  refine model_read_sum gen wordTermBody (offB g) q F R S N H t l w
    (wordTermData d U q F R S W T) _ pos (read_index h) h.hl ?_
  intro z hz
  have ctx := prepend h.hp (prepend h.perm (prepend h.hq (prepend h.hF (prepend h.hR
    (prepend h.wj (prepend hE (prepend hJ (prepend hL (prepend h.hl (prepend hz nil))))))))))
  exact close (maximal M y) ctx (weighted_tag a b D d F R S X V W Λ j l L E J z
    (item ctx 0) (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 4) (item ctx 5)
    (item ctx 6) (item ctx 7) (item ctx 8) (item ctx 9) (item ctx 10))

#print axioms read_modulus
#print axioms read_index
#print axioms read_offset_block
#print axioms read_prefactor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
