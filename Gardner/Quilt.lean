module

public import Gardner.QuiltCertificate

@[expose] public section

namespace Gardner.Quilt

theorem eleven_squares_necessary {pieces : List Square} (h : IsQuilt pieces) :
    11 ≤ pieces.length := lower_of_obstruction checked_obstruction h

/-- The least number of proper integer-sided squares tiling the board is eleven. -/
theorem optimum :
    (∃ pieces : List Square, IsQuilt pieces ∧ pieces.length = 11) ∧
    (∀ pieces : List Square, IsQuilt pieces → 11 ≤ pieces.length) :=
  ⟨⟨exampleQuilt, eleven_squares_suffice⟩, fun _ h => eleven_squares_necessary h⟩

end Gardner.Quilt
