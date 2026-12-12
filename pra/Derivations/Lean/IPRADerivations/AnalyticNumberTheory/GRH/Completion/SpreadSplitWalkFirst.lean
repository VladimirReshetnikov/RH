import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitWalkLast

/-! Use the first column of the accepted representative as
the common vector in each fibre. The forward orbit starts
with precisely this column, read from the first-vector key. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support subst_dimension subst_support)
open SpreadKrylov (word rows subst_word placeKey firstWord subst_placeKey sameMatrix subst_sameMatrix
  equalMod subst_equalMod word_congr separatesAt subst_distinctPair)
open SpreadKrylov (dot subst_dot mixed_at row_at col_at fixedLast subst_fixedLast subst_args)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (subst_digit)
open SpreadKrylov (args read_word columns reverseRows starts lastDual subst_starts subst_lastDual
  subst_columns subst_reverseRows subst_firstWord)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace ChainList

def firstColumn (w l a i : PTm n) :=
  let h := LocalImages.header w
  let g := LocalImages.representative keep w l a
  cell (fstT (fstT h)) (sndT (fstT h)) (LocalImages.groupAt w g) l i zero

def vectors : PTm 2 :=
  let t := sndT (var 1)
  firstColumn (sndT t) (fstT t) (fstT (var 1)) (var 0)

def firstSeed : PTm 1 := fstT (sndT (sndT (var 0)))

def orbit := forward dualTable firstSeed

ipra_subst firstColumn [LocalImages.subst_header,LocalImages.subst_representative,LocalImages.subst_groupAt]

theorem vector_entry (p r k s d l v a i : PTm n) :
    let t := pairT l (query p r k s d)
    let z := key p r k s d l v
    let N := dimension r k
    Γ ⊢[PRAAx] inst2 vectors i (pairT a t) ≐ cell p N (basis p N s z a) l i zero := by
  intro t z N
  have e : Γ ⊢[PRAAx] inst2 vectors i (pairT a t) ≐ firstColumn (query p r k s d) l a i := by
    unfold t
    ipra_eval [vectors,subst_firstColumn]
  let V := support p r k s
  let u := blockPayload p r k s (chainForm p r k s)
  let g := inst2 owner a z
  have h : Γ ⊢[PRAAx] LocalImages.header (query p r k s d) ≐ parameters p N s :=
    LocalImages.source_header p N s V d u
  have b : Γ ⊢[PRAAx] LocalImages.groupAt (query p r k s d) g ≐ basis p N s z a :=
    LocalImages.source_word p N s V d u g
  have q : Γ ⊢[PRAAx] g ≐ LocalImages.representative keep (query p r k s d) l a :=
    owner_at p N (r+r) v l _ _
  ipra_rw [q] at b using [LocalImages.subst_groupAt]
  refine e.eqTrans ?_
  dsimp only [firstColumn]
  ipra_rw [b,h] using [subst_cell]
  unfold parameters
  ipra_pair_simp using [subst_cell]

theorem first_seed (p N L v t : PTm n) :
    Γ ⊢[PRAAx] inst1 firstSeed (args p N L (pairT v t)) ≐ v := by
  simp only [inst1,firstSeed,subst_fstT,subst_sndT,Syn.subst_var,Matrix.cons_val_zero]
  unfold args
  ipra_pair_simp

theorem orbit_entry (p r k s d l a i : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i (dimension r k)) :
    let t := pairT l (query p r k s d)
    let N := dimension r k
    let z := placeKey vectors p N (r+r) t a
    Γ ⊢[PRAAx] inst2 orbit i (pairT zero z) ≐ cell p N (basis p N s z a) l i zero := by
  intro t N z
  let v := firstWord vectors p N t a
  have h := forward_at (Γ := Γ) dualTable firstSeed p N (r+r) (pairT v t) i
  ipra_rw [first_seed] at h using [subst_digit]
  have e := (read_word vectors p N (pairT a t) i hp hi).eqTrans
    (congrAp2 remF (vector_entry p r k s d l v a i) (.eqRefl _))
  exact h.eqTrans (e.eqTrans (Division.div_mod_of_lt (Common.pos_of_two_le hp) (Euler.rem_lt hp _)).andE₂)

#print axioms vector_entry
#print axioms orbit_entry

end ChainList

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
