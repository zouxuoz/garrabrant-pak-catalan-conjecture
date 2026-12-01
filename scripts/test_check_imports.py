#!/usr/bin/env python3
"""Unit tests for scripts/check_imports.py."""
from check_imports import check_source


def test_rules():
    assert (
        check_source(
            "GarrabrantPakCatalan.lean",
            "import GarrabrantPakCatalan.Core\n"
            "import GarrabrantPakCatalan.Obstruction\n"
            "import GarrabrantPakCatalan.Corollaries\n",
        )
        == []
    )
    assert (
        check_source(
            "GarrabrantPakCatalan.lean",
            "import GarrabrantPakCatalan.Core.Defs\n",
        )
        != []
    )
    assert (
        check_source(
            "GarrabrantPakCatalan/Core.lean",
            "import GarrabrantPakCatalan.Core.Defs\n",
        )
        == []
    )
    assert (
        check_source(
            "GarrabrantPakCatalan/Core.lean",
            "import GarrabrantPakCatalan.Core.Defs\ndef x := 1\n",
        )
        != []
    )
    assert (
        check_source(
            "GarrabrantPakCatalan/Core/Defs.lean",
            "import GarrabrantPakCatalan.Obstruction.CartierLift\n",
        )
        != []
    )
    assert (
        check_source(
            "GarrabrantPakCatalan/Obstruction/CartierLift.lean",
            "import GarrabrantPakCatalan.Core.Defs\n",
        )
        == []
    )
    assert (
        check_source(
            "GarrabrantPakCatalan/Obstruction/CartierLift.lean",
            "import GarrabrantPakCatalan.Corollaries.FussCatalan\n",
        )
        != []
    )
    assert (
        check_source(
            "GarrabrantPakCatalan/Corollaries/FussCatalan.lean",
            "import GarrabrantPakCatalan.Obstruction.MainTheorem\n",
        )
        == []
    )
    assert (
        check_source(
            "GarrabrantPakCatalan/Corollaries/FussCatalan.lean",
            "import GarrabrantPakCatalan.Core\n",
        )
        != []
    )
    assert (
        check_source(
            "GarrabrantPakCatalan/Corollaries/FussCatalan.lean",
            "import GarrabrantPakCatalanTests.Axioms\n",
        )
        != []
    )
    assert (
        check_source(
            "GarrabrantPakCatalanTests/Axioms.lean",
            "import GarrabrantPakCatalan\n",
        )
        == []
    )
    print("    ok: check_imports self-tests pass")


if __name__ == "__main__":
    test_rules()
