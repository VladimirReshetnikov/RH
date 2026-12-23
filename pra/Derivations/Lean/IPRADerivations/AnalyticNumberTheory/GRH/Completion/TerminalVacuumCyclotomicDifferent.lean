import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicExactness
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicProgramCofactor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SelectedLevelDiscriminant
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PlusPower
import IPRADerivations.DiophantineNumberTheory.GcdList

/-! The actual cyclotomic multiplication rows for the different and
its integral cofactor multiply to the conductor in the monic quotient. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicDifferent

open_ipra
open LeanProofs.IPRA.Analysis
open CyclotomicCompositeValues (phi_degree_positive)
open CyclotomicExactDivides (cyclotomic_divides)
open CyclotomicProgramCofactor (cofactorProgram program_length program_shape program_integer program_match)
open CyclotomicProgramTable (cyclotomicDegree cyclotomicRow cyclotomic_row_length
  cyclotomic_row_shape cyclotomic_row_integer)
open CyclotomicRowsConstantBridge (constant_of_cyclotomic_rows)
open CyclotomicRowsEulerRows (differentRows different_integer different_match cofactorRows cofactor_integer cofactor_match)
open CyclotomicRowsIntegerCompanion (integerRows multiplication_matrix_integer)
open FinalLevelDifferentNorm (normMagnitude)
open RationalMonicConstantNorm (constantValues)
open GaussianRationalSyntheticBounds (natCode)
open RationalGaussianEmbedding (embed scalarZero)
open RationalMonicSplitProduct (productRemainder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def different (k : PTm n) := differentRows (cyclotomicRow (succ k)) (cyclotomicDegree (succ k))

def cofactor (k : PTm n) :=
  let F := cyclotomicRow (succ k)
  let m := cyclotomicDegree (succ k)
  cofactorRows F (cofactorProgram F m k) m k

def differentNorm (k : PTm n) := normMagnitude (cyclotomicRow (succ k)) (different k) (cyclotomicDegree (succ k))

/-- Both actual factors have integer scalar rows. The product has
constant remainder equal to the conductor, in the same monic chart. -/
theorem different_product (k : PTm n) :
    let P := succ k
    let m := cyclotomicDegree P
    let F := cyclotomicRow P
    let I := different k
    let C := cofactor k
    let product := productRemainder F I C m
    Γ ⊢[PRAAx] integerRows I m zero ⋏ integerRows C m zero ⋏
      constantValues (RationalRowSpanGaussianEmbedding.matrix product m one) m
        (embed scalarZero) (embed (natCode P)) := by
  intro P m F I C product
  let R := cofactorProgram F m k
  have hm := phi_degree_positive P (Common.one_le_succ (Γ := Γ) k)
  have len := cyclotomic_row_length (Γ := Γ) P
  have shape := cyclotomic_row_shape (Γ := Γ) P
  have integer := cyclotomic_row_integer (Γ := Γ) P
  have hExact := TerminalVacuumCyclotomicExactness.exact_at (Γ := Γ) k
  have cLen := program_length (Γ := Γ) F m k
  have cShape := program_shape (Γ := Γ) F m k
  have cIntegral := program_integer F m k hm shape integer
  exact .andI (different_integer F m hm len shape integer)
    (.andI (cofactor_integer F R m k hm len shape cLen cShape integer cIntegral)
      (constant_of_cyclotomic_rows F I C m k P hm len shape (.eqRefl P)
        (cyclotomic_divides k hExact hm) (different_match F m hm len shape)
        (cofactor_match F R m k hm len shape cLen cShape (program_match F m k hm len shape))))

/-- In particular the norm of the computed different is supported
only on primes of the original cyclotomic conductor. -/
theorem norm_divides (k : PTm n) :
    Γ ⊢[PRAAx] dvd (differentNorm k) (pw (succ k) (cyclotomicDegree (succ k))) := by
  let P := succ k
  let m := cyclotomicDegree P
  let F := cyclotomicRow P
  let G := different k
  let H := cofactor k
  have hP := Common.one_le_succ (Γ := Γ) k
  have fields := different_product (Γ := Γ) k
  have hm := phi_degree_positive P hP
  have shape := cyclotomic_row_shape (Γ := Γ) P
  have integer := cyclotomic_row_integer (Γ := Γ) P
  have gShape := CyclotomicRowsEulerRows.different_shape (Γ := Γ) F m
  have hShape := CyclotomicRowsEulerRows.cofactor_shape (Γ := Γ) F (cofactorProgram F m k) m k
  exact SelectedLevelDiscriminant.norm_dvd_of_cofactor_remainder F G H P m hm
    (cyclotomic_row_length P) hP shape gShape hShape
    (multiplication_matrix_integer F G m hm shape gShape integer fields.andE₁)
    (multiplication_matrix_integer F H m hm shape hShape integer fields.andE₂.andE₁) fields.andE₂.andE₂

/-- The two computed different scales are coprime whenever the twist
prime is coprime to the cyclotomic conductor. -/
theorem norm_coprime (d k : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (cop : Γ ⊢[PRAAx] gcd d (succ k) ≐ one) :
    Γ ⊢[PRAAx] gcd d (differentNorm k) ≐ one := by
  let N := differentNorm k
  let m := cyclotomicDegree (succ k)
  have dPos := Common.pos_of_one_le hd
  have gPos := Foundations.ChineseRemainder.gcd_pos (B := N) dPos
  have factors := gcd_dvd_at gPos
  have onPower := LeanProofs.IPRA.AnalyticNumberTheory.PlusPower.cop_pow dPos cop m
  have right := LeanProofs.IPRA.DiophantineNumberTheory.GcdList.dvd_trans_all factors.andE₂ (norm_divides k)
  have both := LeanProofs.IPRA.DiophantineNumberTheory.Coprime.gcd_greatest' gPos factors.andE₁ right
  exact LeanProofs.IPRA.DiophantineNumberTheory.Coprime.eq_one_of_dvd_one gPos (dvd_congr onPower both)

#print axioms different_product
#print axioms norm_divides
#print axioms norm_coprime

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicDifferent
