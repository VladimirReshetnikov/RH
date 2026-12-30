import IPRADerivations.DiophantineNumberTheory.QuadraticTraceDigit

/-! # Signed columns for a quadratic trace pairing

One parameter x supplies the two raw integer columns A and B.
The internal data add a length N, a modulus P and a root r. The
matrix R is addressed by row and modulus. The Euclidean quotient
program is total, including on words rejected by the support test. -/

set_option autoImplicit false
set_option maxHeartbeats 1120000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns

open_ipra

open LeanProofs.IPRA.ZB (bundle bundle_at action actionArgs subst_actionArgs)
open SignedEuclidean (quotient subst_quotient)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (N P r x : PTm n) := pairT N (pairT P (pairT r x))
ipra_subst data

private theorem read (f : ZT 5) (N P r x i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((bundle (k := 3) f).val i (data N P r x)) (f.subst ![i,N,P,r,x]) :=
  bundle_at (k := 3) f i ![N,P,r,x]

def lift (B : ZB) : ZB :=
  bundle (k := 3) (B.val (var 0) (var 4))

theorem lift_at (B : ZB) (N P r x i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((lift B).val i (data N P r x))
      (B.val i x) := by
  have e := read (Γ := Γ) (B.val (var 0) (var 4)) N P r x i
  simp only [ZB.subst_val] at e
  exact e

def delta (A B : ZB) : ZB :=
  bundle (k := 3) (A.val (var 0) (var 4) - (ZT.ofNat (two*(var 3)) - ZT.ofNat one)*B.val (var 0) (var 4))

theorem delta_at (A B : ZB) (N P r x i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((delta A B).val i (data N P r x))
      (A.val i x - (ZT.ofNat (two*r) - ZT.ofNat one)*B.val i x) := by
  have e := read (Γ := Γ) (A.val (var 0) (var 4) - (ZT.ofNat (two*(var 3)) - ZT.ofNat one)*B.val (var 0) (var 4)) N P r x i
  simp only [ZB.subst_val,ZT.subst_sub,ZT.subst_mul,ZT.subst_ofNat,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero] at e
  exact e

def u (A B : ZB) : ZB :=
  bundle (k := 3) (quotient ((delta A B).val (var 0) (data (var 1) (var 2) (var 3) (var 4))) (two*(var 2)))

theorem u_at (A B : ZB) (N P r x i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((u A B).val i (data N P r x))
      (quotient ((delta A B).val i (data N P r x)) (two*P)) := by
  have e := read (Γ := Γ) (quotient ((delta A B).val (var 0) (data (var 1) (var 2) (var 3) (var 4))) (two*(var 2))) N P r x i
  simp only [ZB.subst_val,subst_quotient,subst_data,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero] at e
  exact e

def a (A B : ZB) : ZB :=
  bundle (k := 3) ((ZT.ofNat (var 3) - ZT.ofNat one) * (lift B).val (var 0) (data (var 1) (var 2) (var 3) (var 4)) +
    ZT.ofNat (var 2) * (u A B).val (var 0) (data (var 1) (var 2) (var 3) (var 4)))

theorem a_at (A B : ZB) (N P r x i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((a A B).val i (data N P r x))
      ((ZT.ofNat r - ZT.ofNat one) * (lift B).val i (data N P r x) +
    ZT.ofNat P * (u A B).val i (data N P r x)) := by
  have e := read (Γ := Γ) ((ZT.ofNat (var 3) - ZT.ofNat one) * (lift B).val (var 0) (data (var 1) (var 2) (var 3) (var 4)) +
    ZT.ofNat (var 2) * (u A B).val (var 0) (data (var 1) (var 2) (var 3) (var 4))) N P r x i
  simp only [ZB.subst_val,subst_data,ZT.subst_sub,ZT.subst_ofNat,ZT.subst_mul,ZT.subst_add,one,PTm.subst_succ,PTm.subst_zero] at e
  exact e

def v (R B : ZB) : ZB :=
  bundle (k := 3) (quotient ((action R (lift B)).val (var 0) (actionArgs (var 1) (var 2) (data (var 1) (var 2) (var 3) (var 4)))) (var 2))

theorem v_at (R B : ZB) (N P r x i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((v R B).val i (data N P r x))
      (quotient ((action R (lift B)).val i (actionArgs N P (data N P r x))) P) := by
  have e := read (Γ := Γ) (quotient ((action R (lift B)).val (var 0) (actionArgs (var 1) (var 2) (data (var 1) (var 2) (var 3) (var 4)))) (var 2)) N P r x i
  simp only [ZB.subst_val,subst_actionArgs,subst_data,subst_quotient] at e
  exact e

def z (R A B : ZB) : ZB :=
  bundle (k := 3) ((ZT.ofNat (var 3) - ZT.ofNat one) * (v R B).val (var 0) (data (var 1) (var 2) (var 3) (var 4)) +
    ZT.ofNat one * (action R (u A B)).val (var 0) (actionArgs (var 1) (var 2) (data (var 1) (var 2) (var 3) (var 4))))

theorem z_at (R A B : ZB) (N P r x i : PTm n) :
    Γ ⊢[PRAAx] ZT.eq ((z R A B).val i (data N P r x))
      ((ZT.ofNat r - ZT.ofNat one) * (v R B).val i (data N P r x) +
    ZT.ofNat one * (action R (u A B)).val i (actionArgs N P (data N P r x))) := by
  have e := read (Γ := Γ) ((ZT.ofNat (var 3) - ZT.ofNat one) * (v R B).val (var 0) (data (var 1) (var 2) (var 3) (var 4)) +
    ZT.ofNat one * (action R (u A B)).val (var 0) (actionArgs (var 1) (var 2) (data (var 1) (var 2) (var 3) (var 4)))) N P r x i
  simp only [ZB.subst_val,subst_data,subst_actionArgs,ZT.subst_sub,ZT.subst_ofNat,ZT.subst_mul,ZT.subst_add,one,PTm.subst_succ,PTm.subst_zero] at e
  exact e

#print axioms lift_at
#print axioms delta_at
#print axioms u_at
#print axioms a_at
#print axioms v_at
#print axioms z_at

end LeanProofs.IPRA.DiophantineNumberTheory.QuadraticTracePairing.Columns
