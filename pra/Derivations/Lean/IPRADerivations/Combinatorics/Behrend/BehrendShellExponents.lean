import IPRADerivations.Combinatorics.Behrend.BehrendPlaceCongruence
import IPRADerivations.Foundations.FiniteLargestFiber

/-! Enumerate the selected shell and bound its packed exponents.
The corresponding powers of a unit are distinct when its order covers
the entire range of exponents. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Combinatorics.BehrendShellExponents

open_ipra
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (subst_packed packed_lt)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence entry subst_entry sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord)
open LeanProofs.IPRA.AnalyticNumberTheory.CrtBijection (rem_small)
open BehrendDigitShell (boxDigit boxClass box_digits_below shellCount shellRadius shell_cardinality
  embeddedCode embedded_code_injective)
open BehrendPlaceCongruence (exponents_congruent)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def indices (N H : PTm n) : PTm n :=
  Foundations.FiniteLargestFiber.classList boxClass (pw H N) (pairT N H) (shellRadius N H)

private def codeBody : PTm 2 :=
  let p := fstT (var 1)
  let q := sndT (var 1)
  embeddedCode (fstT p) (entry (sndT q) (var 0)) (sndT p) (fstT q)

/-- The exact radix exponent list mapped from the selected digit-box
indices. -/
def exponents (N H B : PTm n) : PTm n :=
  sequence codeBody (shellCount N H) (pairT (pairT N H) (pairT B (indices N H)))

theorem length_eq (N H B : PTm n) : Γ ⊢[PRAAx] length (exponents N H B) ≐ shellCount N H :=
  sequence_length _ _ _

theorem length_bound (N H B : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] le (pw H N) ((N*(H*H))*length (exponents N H B)) :=
  le_congr (.eqRefl _) (congrMul (.eqRefl _) (length_eq N H B).eqSymm)
    (shell_cardinality N H hN hH).andE₂

theorem index_at (N H r : PTm n) (hr : Γ ⊢[PRAAx] lt r (shellCount N H)) :
    let e := entry (indices N H) r
    Γ ⊢[PRAAx] lt e (pw H N) ⋏ inst2 boxClass e (pairT N H) ≐ shellRadius N H :=
  Foundations.FiniteLargestFiber.ClassList.member boxClass (pw H N) (pairT N H) (shellRadius N H) r hr

theorem exponent_at (N H B r : PTm n) (hr : Γ ⊢[PRAAx] lt r (shellCount N H)) :
    Γ ⊢[PRAAx] entry (exponents N H B) r ≐ embeddedCode N (entry (indices N H) r) H B := by
  let ls := indices N H
  let x := pairT (pairT N H) (pairT B ls)
  have p : Γ ⊢[PRAAx] fstT x ≐ pairT N H := fst_pair (pairT N H) (pairT B ls)
  have q : Γ ⊢[PRAAx] sndT x ≐ pairT B ls := snd_pair (pairT N H) (pairT B ls)
  have dim := (congrFst p).eqTrans (fst_pair N H)
  have width := (congrSnd p).eqTrans (snd_pair N H)
  have radix := (congrFst q).eqTrans (fst_pair B ls)
  have listRead := (congrSnd q).eqTrans (snd_pair B ls)
  have elem := entry_congr listRead (.eqRefl r)
  have bodyRead : Γ ⊢[PRAAx] inst2 codeBody r x ≐ embeddedCode N (entry ls r) H B := by
    simp only [codeBody,embeddedCode,inst2,subst_packed,subst_entry,subst_fstT,subst_sndT,
      subst_pairT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
    exact congrAp2 (sumF _) dim (congrPairT radix (congrPairT elem width))
  exact (sequence_decode codeBody (x := x) hr).eqTrans bodyRead

theorem exponent_bound (N H B r : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hB : Γ ⊢[PRAAx] le H B)
    (hr : Γ ⊢[PRAAx] lt r (shellCount N H)) :
    Γ ⊢[PRAAx] lt (entry (exponents N H B) r) (pw B N) := by
  let e := entry (indices N H) r
  have bounded : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      lt (inst2 boxDigit (var 0) (Syn.shift (pairT e H))) (Syn.shift B)) := by
    refine .allI (.impI ?_)
    exact lt_of_lt_of_le ((box_digits_below N e H hH).allOpen.wk.impE Prf.hyp0)
      (Order.shift_le hB).wk
  exact lt_congr (exponent_at N H B r hr).eqSymm (.eqRefl _)
    (packed_lt boxDigit N (pairT e H) B bounded)

/-- The powers of a unit at distinct enumerated
positions are distinct whenever the radix size fits inside its order. -/
theorem powers_distinct (N H B r s g M : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hB : Γ ⊢[PRAAx] le H B)
    (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) (hg : Γ ⊢[PRAAx] gcd g M ≐ one)
    (room : Γ ⊢[PRAAx] le (pw B N) (ord g M))
    (hrs : Γ ⊢[PRAAx] lt r s) (hs : Γ ⊢[PRAAx] lt s (shellCount N H)) :
    Γ ⊢[PRAAx] neg (rem (pw g (entry (exponents N H B) r)) M ≐
      rem (pw g (entry (exponents N H B) s)) M) := by
  let O := ord g M
  let a := entry (exponents N H B) r
  let b := entry (exponents N H B) s
  have hO : Γ ⊢[PRAAx] O ≐ succ (pred O) :=
    Common.succ_pos (LeanProofs.IPRA.AnalyticNumberTheory.Order.mu g M)
  have hr := lt_of_lt_of_le hrs (le_of_lt hs)
  have aSmall := lt_of_lt_of_le (exponent_bound N H B r hH hB hr) room
  have bSmall := lt_of_lt_of_le (exponent_bound N H B s hH hB hs) room
  have rCode := exponent_at N H B r hr
  have sCode := exponent_at N H B s hs
  have strict := Foundations.FiniteLargestFiber.ClassList.increasing boxClass (pw H N) (pairT N H)
    (shellRadius N H) r s hrs hs
  refine .impI ?_
  have residues := exponents_congruent g a b M hM.wk hg.wk Prf.hyp0
  have same := (rem_small hO.wk aSmall.wk).eqSymm.eqTrans
    (residues.eqTrans (rem_small hO.wk bSmall.wk))
  have eqCodes := rCode.wk.eqSymm.eqTrans (same.eqTrans sCode.wk)
  have eqIndices := embedded_code_injective N (entry (indices N H) r) (entry (indices N H) s) H B
    hH.wk hB.wk (index_at N H r hr).andE₁.wk (index_at N H s hs).andE₁.wk eqCodes
  exact le_lt_absurd _ (le_congr eqIndices (.eqRefl _) (le_refl _)) strict.wk

end LeanProofs.IPRA.Combinatorics.BehrendShellExponents

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendShellExponents
export LeanProofs.IPRA.Combinatorics.BehrendShellExponents
  (indices exponents length_eq length_bound index_at exponent_at exponent_bound
   powers_distinct)
end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BehrendShellExponents
