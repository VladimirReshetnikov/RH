import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedTwistConjugation
import IPRADerivations.Algebra.FiniteFields.Words.PrimaryConjugation
import IPRADerivations.Algebra.FiniteFields.Words.PrimaryTriangular

/-! # Averaging a primary value over a single rectangular block -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
open WordField (valid base subst_valid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d H k l t D T X S : PTm n}

def blockParameters (p N d H k t D T : PTm n) :=
  dims p N d H (pairT (pairT k t) (pairT D T))

private def blockTerm (X y : PTm n) :=
  let p := fstT (fstT (fstT y))
  let N := sndT (fstT (fstT y))
  let d := fstT (sndT (fstT y))
  let H := sndT (sndT (fstT y))
  let k := fstT (fstT (sndT y))
  let t := sndT (fstT (sndT y))
  let D := fstT (sndT (sndT y))
  let T := sndT (sndT (sndT y))
  primaryValue p N d H (triangular p N k t D X T)

def blockWeights : ZB :=
  let v := blockTerm (var 0) (var 1)
  ⟨v.pos,v.neg⟩

ipra_subst blockParameters [subst_dims]
ipra_subst blockTerm [subst_primaryValue,subst_triangular]

private theorem primary_equiv {p' N' d' H' A' A : PTm n}
    (ep : Γ ⊢[PRAAx] p' ≐ p) (en : Γ ⊢[PRAAx] N' ≐ N)
    (ed : Γ ⊢[PRAAx] d' ≐ d) (eh : Γ ⊢[PRAAx] H' ≐ H)
    (ea : Γ ⊢[PRAAx] A' ≐ A) :
    Γ ⊢[PRAAx] ZT.eq (primaryValue p' N' d' H' A') (primaryValue p N d H A) := by
  ipra_rw [ep,en,ed,eh,ea] using [ZT.subst_eq,subst_primaryValue]
  exact ZT.derive rfl

private theorem block_congr {p' N' d' H' k' t' D' T' : PTm n} (X : PTm n)
    (ep : Γ ⊢[PRAAx] p' ≐ p) (en : Γ ⊢[PRAAx] N' ≐ N)
    (ed : Γ ⊢[PRAAx] d' ≐ d) (eh : Γ ⊢[PRAAx] H' ≐ H)
    (ek : Γ ⊢[PRAAx] k' ≐ k) (et : Γ ⊢[PRAAx] t' ≐ t)
    (ea : Γ ⊢[PRAAx] D' ≐ D) (eb : Γ ⊢[PRAAx] T' ≐ T) :
    Γ ⊢[PRAAx] ZT.eq (primaryValue p' N' d' H' (triangular p' N' k' t' D' X T'))
      (primaryValue p N d H (triangular p N k t D X T)) := by
  refine primary_equiv ep en ed eh ?_
  ipra_rw [ep,en,ek,et,ea,eb] using [subst_triangular]

theorem blockWeights_at (p N d H k t D T X : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (blockWeights.val X (blockParameters p N d H k t D T))
      (primaryValue p N d H (triangular p N k t D X T)) := by
  change Γ ⊢[PRAAx] ZT.eq ((blockTerm (var 0) (var 1)).subst ![X,blockParameters p N d H k t D T]) _
  simp only [subst_blockTerm,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold blockTerm blockParameters dims
  refine block_congr X ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · ipra_rw [fst_pair,fst_pair,fst_pair]
  · ipra_rw [fst_pair,fst_pair,snd_pair]
  · ipra_rw [fst_pair,snd_pair,fst_pair]
  · ipra_rw [fst_pair,snd_pair,snd_pair]
  · ipra_rw [snd_pair,fst_pair,fst_pair]
  · ipra_rw [snd_pair,fst_pair,snd_pair]
  · ipra_rw [snd_pair,snd_pair,fst_pair]
  · ipra_rw [snd_pair,snd_pair,snd_pair]

theorem blockWeights_sum (h : Γ ⊢[PRAAx] valid p d H) (hn : Γ ⊢[PRAAx] N ≐ k+t)
    (hk : Γ ⊢[PRAAx] le one k) (ht : Γ ⊢[PRAAx] le one t)
    (a : Γ ⊢[PRAAx] lt D (size p k k)) (b : Γ ⊢[PRAAx] lt T (size p t t)) :
    Γ ⊢[PRAAx] ZT.eq (blockWeights.sum (size p k t) (blockParameters p N d H k t D T))
      (ZT.ofNat zero) := by
  refine primary_triangular_sum h hn hk ht a b ?_
  unfold triangularValues
  ipra_enter [_hx] using [subst_blockParameters,ZB.subst_val]
  exact blockWeights_at _ _ _ _ _ _ _ _ _

theorem primary_lineTwist (Z : PTm n) (h : Γ ⊢[PRAAx] valid p d H)
    (hn : Γ ⊢[PRAAx] N ≐ k+t) (hk : Γ ⊢[PRAAx] k ≐ one+l)
    (hd : Γ ⊢[PRAAx] lt D (size p k k)) (ht : Γ ⊢[PRAAx] lt T (size p t t))
    (hx : Γ ⊢[PRAAx] lt X (size p one t)) (hs : Γ ⊢[PRAAx] lt S (size p l t)) :
    Γ ⊢[PRAAx] ZT.eq (blockWeights.val (lineTwist p k l t D T Z X S) (blockParameters p N d H k t D T))
      (primaryValue p N d H (triangular p N k t D (lineBlock p k l t D Z X) T)) := by
  have hp := base h
  have b := blockShear_basis hp hn (vertical_lt t zero S (le_trans Common.one_le_two hp) hk)
  have e := primary_conjugation (triangular p N k t D (lineTwist p k l t D T Z X S) T) h b
  ipra_rw [lineTwist_conjugate Z hp hn hk hd ht hx hs] at e using [ZT.subst_eq,subst_primaryValue]
  exact ZT.derive ((ZT.toZ_eq (blockWeights_at _ _ _ _ _ _ _ _ _)).trans (ZT.toZ_eq e).symm)

#print axioms blockWeights_sum
#print axioms primary_lineTwist

end LeanProofs.IPRA.Algebra.FiniteFields
