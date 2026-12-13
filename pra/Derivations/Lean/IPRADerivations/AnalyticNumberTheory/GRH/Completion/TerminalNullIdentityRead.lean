import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullIdentity

/-! A vanished coordinate form annihilates the corresponding cell of
the computed basis. Its reduction follows from the last shear, even
when the last constraint itself was redundant. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open HeckeColengthPackedMinor (modulus width)
open TerminalJetResidueProducts (scaledCoordinates zeroCoordinates zero_coordinates_at)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A nonempty prefix always ends in a literal residue matrix product. -/
private theorem run_reduced_at (p D S A h m B k i t l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hi : Γ ⊢[PRAAx] lt i h) (ht : Γ ⊢[PRAAx] lt t h) :
    let P := packet p D S
    let g := fstT (run p D S A h m B k)
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] lt (entry (cell g i t) l) (modulus P)) := by
  intro P g hl
  unfold g
  ipra_rw [Common.pos_of_one_le hk,run_succ]
  unfold update
  dsimp only
  ipra_rw [fst_pair]
  exact product_reduced_at P (tensor p D) _ _ h h i t l (positive D S hp) hi ht hl

theorem basis_reduced_at (p D S A h m B i t l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hi : Γ ⊢[PRAAx] lt i h) (ht : Γ ⊢[PRAAx] lt t h) :
    let P := packet p D S
    let g := basis p D S A h m B
    (Γ ⊢[PRAAx] lt l (width P)) →
    (Γ ⊢[PRAAx] lt (entry (cell g i t) l) (modulus P)) :=
  run_reduced_at p D S A h m B m i t l hp hm hi ht

/-- This conclusion modulo the packet modulus needs no reduction
hypothesis on the test matrix or the frame. -/
theorem identity_remainder_zero (p D S g A h m i j t l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j m) (ht : Γ ⊢[PRAAx] lt t h) :
    let P := packet p D S
    let C := tensor p D
    (Γ ⊢[PRAAx] identityColumn P A h j t) → (Γ ⊢[PRAAx] vanish P C g A h m i j) →
    (Γ ⊢[PRAAx] lt l (width P)) → (Γ ⊢[PRAAx] rem (entry (cell g i t) l) (modulus P) ≐ zero) := by
  intro P C col van hl
  exact (identity_value_at p D S g A h m i j t l hp hD hi hj ht col hl).eqSymm.eqTrans
    (zero_coordinates_at _ _ _ van hl)

private theorem reduced_read (q d Y l : PTm n) (red : Γ ⊢[PRAAx] scaledCoordinates q d one Y Y)
    (hl : Γ ⊢[PRAAx] lt l d) : Γ ⊢[PRAAx] entry Y l ≐ rem (entry Y l) q := by
  refine .eqTrans ?_ (congrAp2 remF (one_mul _) (.eqRefl _))
  ipra_elim red at l with [hl] using [scaledCoordinates]

theorem identity_zero (p D S g A h m i j t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j m) (ht : Γ ⊢[PRAAx] lt t h) :
    let P := packet p D S
    let C := tensor p D
    let Y := cell g i t
    (Γ ⊢[PRAAx] identityColumn P A h j t) → (Γ ⊢[PRAAx] vanish P C g A h m i j) →
    (Γ ⊢[PRAAx] scaledCoordinates (modulus P) (width P) one Y Y) →
    (Γ ⊢[PRAAx] zeroCoordinates Y (width P)) := by
  intro P C Y col van red
  unfold zeroCoordinates
  dsimp only [P,C,Y] at *
  ipra_enter [hl] with [hp,hD,hi,hj,ht,col,van,red] using [Fermat.subst_prime]
  ipra_scope l sh Δ shifting [p,D,S,g,A,h,m,i,j,t]
  exact (reduced_read _ _ _ _ red hl).eqTrans
    (identity_remainder_zero p' D' S' g' A' h' m' i' j' t' l hp hD hi hj ht col van hl)

/-- For the computed null frame a live coordinate slot below its price
gives actual coordinate vanishing without any extra reduction condition. -/
theorem basis_zero_of_identity (p D S A h m B i j t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j m) (ht : Γ ⊢[PRAAx] lt t h)
    (col : Γ ⊢[PRAAx] identityColumn (packet p D S) A h j t)
    (low : Γ ⊢[PRAAx] lt (entry (costs p D S A h m B) i) (entry B j)) :
    Γ ⊢[PRAAx] zeroCoordinates (cell (basis p D S A h m B) i t) (width (packet p D S)) := by
  have hh : Γ ⊢[PRAAx] le one h := lt_of_le_of_lt (zero_le _) hi
  have hm : Γ ⊢[PRAAx] le one m := lt_of_le_of_lt (zero_le _) hj
  have van := below_price p D S A h m B i j hp hD hh hi hj low
  unfold zeroCoordinates
  ipra_enter [hl] with [hp,hD,hi,hj,ht,col,van,hm] using [Fermat.subst_prime]
  ipra_scope l sh Δ shifting [p,D,S,A,h,m,B,i,j,t]
  have red := basis_reduced_at p' D' S' A' h' m' B' i' t' l hp hm hi ht hl
  have eq := (Division.div_mod_of_lt (Common.pos_of_one_le (positive D' S' hp)) red).andE₂
  exact eq.eqSymm.eqTrans (identity_remainder_zero p' D' S' _ A' h' m' i' j' t' l
    hp hD hi hj ht col van hl)

#print axioms basis_reduced_at
#print axioms identity_remainder_zero
#print axioms identity_zero
#print axioms basis_zero_of_identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
