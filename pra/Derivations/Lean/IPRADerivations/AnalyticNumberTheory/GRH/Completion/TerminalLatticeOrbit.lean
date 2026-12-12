import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeCorrected
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStandardCutoff

/-! Eliminate both powers from the local lattice obligations. At each
outer step read the volume, gamma and crossed Gram coordinates from
the finite packet. Compute the full transition by multiplying the
three blocks and then multiplying along the outer chain. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open Primes (prime)
open RationalMatrixProductDeterminant (subst_product)
open TerminalCorrectedElement (matrix)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalLatticeCorrected (coordinates data corrected)
open TerminalLatticeMap (carries subst_carries)
open TerminalLatticePath (steps walk subst_walk)
open TerminalLocalProfile (operator)
open TerminalStandardCutoff (subst_matrix)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst coordinates [subst_product,subst_walk]

def body : PTm 2 :=
  let s := sndT (sndT (var 1))
  coordinates (fstT (var 1)) (fstT (sndT (var 1)))
    (entry (fstT s) (var 0)) (entry (fstT (sndT s)) (var 0)) (entry (sndT (sndT s)) (var 0))

def table (m u T U V P : PTm n) :=
  sequence body P (pairT m (pairT u (pairT T (pairT U V))))

ipra_subst table [subst_sequence]

theorem read (m u T U V P i : PTm n) (hi : Γ ⊢[PRAAx] lt i P) :
    Γ ⊢[PRAAx] entry (table m u T U V P) i ≐
      coordinates m u (entry T i) (entry U i) (entry V i) := by
  refine (sequence_decode body (x := pairT m (pairT u (pairT T (pairT U V)))) hi).eqTrans ?_
  ipra_eval [body,subst_coordinates,subst_entry]

def chain (p F D G Z m u B K T U V P : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift P) ⟶ data (Syn.shift p) (Syn.shift F) (Syn.shift D)
    (Syn.shift G) (Syn.shift Z) (Syn.shift m) (Syn.shift u)
    (entry (Syn.shift B) (succ (var 0))) (entry (Syn.shift B) (var 0))
    (entry (Syn.shift K) (var 0)) (entry (Syn.shift T) (var 0))
    (entry (Syn.shift U) (var 0)) (entry (Syn.shift V) (var 0)))

theorem transitions (p F D G Z m u B K T U V P : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hd : Γ ⊢[PRAAx] rowShape D m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero) (hz : Γ ⊢[PRAAx] rowShape Z m zero)
    (maps : Γ ⊢[PRAAx] chain p F D G Z m u B K T U V P) :
    Γ ⊢[PRAAx] steps p (lift (matrix F D G Z m u) m) B (table m u T U V P) m P := by
  unfold steps
  ipra_enter [hi] with [hp,hm,len,hf,hd,hg,hz] using
    [Fermat.subst_prime,subst_length,subst_rowShape,subst_matrix,subst_table,subst_lift]
  ipra_scope i sh Δ shifting [m,u,T,U,V,P]
  ipra_rw [read m' u' T' U' V' P' i hi] using [subst_carries,subst_lift,subst_matrix,subst_entry]
  exact corrected _ _ _ _ _ _ _ _ _ _ _ _ _ hp hm len hf hd hg hz (maps.allOpen.wk.impE hi)

theorem powered (p F D G Z m u B K T U V P : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hd : Γ ⊢[PRAAx] rowShape D m zero)
    (hg : Γ ⊢[PRAAx] rowShape G m zero) (hz : Γ ⊢[PRAAx] rowShape Z m zero)
    (maps : Γ ⊢[PRAAx] chain p F D G Z m u B K T U V P) :
    Γ ⊢[PRAAx] carries p (lift (operator (matrix F D G Z m u) m P) m)
      (entry B P) (entry B zero) (walk (table m u T U V P) m P) m :=
  TerminalLatticePath.power p (matrix F D G Z m u) B (table m u T U V P) m P hp
    (transitions p F D G Z m u B K T U V P hp hm len hf hd hg hz maps)

#print axioms read
#print axioms powered

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeOrbit
