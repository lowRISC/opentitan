# Copyright lowRISC contributors (OpenTitan project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0

load("@bazel_tools//tools/build_defs/repo:http.bzl", "http_archive")

lean = module_extension(
    implementation = lambda _: _lean_repos(),
)

def _lean_repos():
    LEAN_VERSION = "4.36.0"

    http_archive(
        name = "lean4",
        url = "https://github.com/leanprover/lean4/releases/download/v{version}/lean-{version}-linux.tar.zst".format(
            version = LEAN_VERSION,
        ),
        sha256 = "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb",
        strip_prefix = "lean-" + LEAN_VERSION + "-linux",
        build_file_content = """
package(default_visibility = ["//visibility:public"])

exports_files(glob(["**"]))

filegroup(
    name = "toolchain_files",
    srcs = glob(["**"]),
)
""",
    )
