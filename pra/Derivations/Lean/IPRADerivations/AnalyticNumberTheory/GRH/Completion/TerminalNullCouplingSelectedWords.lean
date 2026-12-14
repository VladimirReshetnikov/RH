import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingGammaWordsValue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingWordBlocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingProducts

/-! Build the degree and evaluation of the selected coupling product from its routed exponents. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open Fermat (subst_prime)
open HeckeColengthResidueAlgebra (product_congr)
open MinorSubst (degreeWord subst_degreeWord)
open MinorSubst (volume subst_volume)
open TerminalFillingKronecker (labelRange subst_labelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def selectedWordBody : PTm 2 :=
  let u := fstT (var 1)
  let v := fstT (sndT (var 1))
  let w := sndT (sndT (var 1))
  let e := entry (sndT w) (var 0)
  gammaWords (sndT u) (fstT v) (fstT (sndT v)) (sndT (sndT v))
    (entry (sndT (fstT w)) e) (pw (fstT u) (entry (fstT (fstT w)) e))

def selectedWords (p d Q b m E T A L : PTm n) :=
  sequence selectedWordBody L (pairT (pairT p d)
    (pairT (pairT Q (pairT b m)) (pairT (pairT E T) A)))
ipra_subst selectedWords [subst_sequence]

theorem selected_words_at (p d Q b m E T A L i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i L) :
    let e := entry A i
    Γ ⊢[PRAAx] entry (selectedWords p d Q b m E T A L) i ≐
      gammaWords d Q b m (entry T e) (pw p (entry E e)) := by
  intro e
  refine (sequence_decode selectedWordBody hi).eqTrans ?_
  unfold e
  ipra_eval [selectedWordBody,subst_gammaWords,subst_entry]

/-- Only the exponent lists are needed. Store them with empty coefficient vectors. -/
def couplingWords (p d Q b m E T A J L : PTm n) :=
  blocks p zero zero zero J (selectedWords p d Q b m E T A L) L
ipra_subst couplingWords [subst_blocks,subst_selectedWords]

private theorem read_factor (p F S H X d U P R a b Y Z : PTm n)
    (hP : Γ ⊢[PRAAx] P ≐ R) (hk : Γ ⊢[PRAAx] a ≐ b) (hY : Γ ⊢[PRAAx] Y ≐ Z)
    (h : Γ ⊢[PRAAx] homogeneous d U R (pw p b + one) ⋏ wordValue p F S H X d U R ≐ Z) :
    Γ ⊢[PRAAx] homogeneous d U P (pw p a + one) ⋏ wordValue p F S H X d U P ≐ Y := by
  ipra_rw [hP,hk,hY] using [subst_homogeneous,subst_wordValue,pw]
  exact h

theorem coupling_words (p F S H X d Q b m E T A J L B r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (perm : Γ ⊢[PRAAx] routes T B Q r) (ha : Γ ⊢[PRAAx] labelRange A L r)
    (hd : Γ ⊢[PRAAx] le (couplingTotal p (chosenExponents E A L) J L) d) :
    let P := couplingWords p d Q b m E T A J L
    let V := selectedValues p F S H X Q b m E T A L
    Γ ⊢[PRAAx] homogeneous d (volume Q b m) P (couplingTotal p (chosenExponents E A L) J L) ⋏
      wordValue p F S H X d (volume Q b m) P ≐
        poweredValues p F S H (unit (liftPacket p F S H)) J V L := by
  intro P V
  refine word_blocks p F S H X d (volume Q b m) (chosenExponents E A L) J
    (selectedWords p d Q b m E T A L) V L hp hF hd ?_ zero zero zero
  unfold V
  ipra_enter [hi] with [hp,hF,perm,ha,hd] using
    [subst_prime,subst_routes,subst_labelRange,subst_couplingTotal,subst_chosenExponents,
     subst_selectedWords,subst_selectedValues,subst_volume]
  ipra_scope i sh Δ shifting [p,F,S,H,X,d,Q,b,m,E,T,A,J,L,B,r]
  have he := selected_edge_lt _ _ _ _ ha hi
  have hv := (route_at _ _ _ _ _ perm he).andE₁
  have hk := chosen_power_lt _ _ _ _ _ _ _ hp hd hi
  exact read_factor p' F' S' H' X' d' (volume Q' b' m') _ _ _ _ _ _
    (selected_words_at p' d' Q' b' m' E' T' A' L' i hi)
    (chosen_exponents_at E' A' L' i hi)
    (selected_value_at p' F' S' H' X' Q' b' m' E' T' A' L' i hi)
    (gamma_words p' F' S' H' X' d' Q' b' m' _ _ _ hp hF hv hk)

#print axioms selected_words_at
#print axioms coupling_words

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
