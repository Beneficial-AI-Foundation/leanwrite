#!/usr/bin/env python3
"""Package existing PNG representations into an ICNS container."""
import struct
import sys
from pathlib import Path

source, destination = map(Path, sys.argv[1:])
representations = [
    (b"icp4", "icon_16x16.png", 16),
    (b"ic11", "icon_16x16@2x.png", 32),
    (b"icp5", "icon_32x32.png", 32),
    (b"ic12", "icon_32x32@2x.png", 64),
    (b"ic07", "icon_128x128.png", 128),
    (b"ic13", "icon_128x128@2x.png", 256),
    (b"ic08", "icon_256x256.png", 256),
    (b"ic14", "icon_256x256@2x.png", 512),
    (b"ic09", "icon_512x512.png", 512),
    (b"ic10", "icon_512x512@2x.png", 1024),
]
chunks = []
for kind, filename, expected_size in representations:
    data = (source / filename).read_bytes()
    assert data[:8] == b"\x89PNG\r\n\x1a\n", filename
    assert struct.unpack(">II", data[16:24]) == (expected_size, expected_size), filename
    chunks.append(kind + struct.pack(">I", len(data) + 8) + data)
payload = b"".join(chunks)
destination.write_bytes(b"icns" + struct.pack(">I", len(payload) + 8) + payload)
